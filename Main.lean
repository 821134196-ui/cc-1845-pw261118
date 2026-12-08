import CursorDelivery

/-!
# CursorDelivery.Main

Runnable acceptance suite for the delivered project.

Run with:

    lake exe cursor_delivery
    # or:  .lake/build/bin/cursor_delivery

The process exits `0` iff every acceptance check passes.  The four sections
cover:

1. the 1,000,000-event append loop with the exact 256-item cache bound and
   timing;
2. a deterministic two-reader interleaving exercising independent progress,
   `noData`, cancellation and cross-reader non-advance;
3. reopen verification on million- and 300-event logs plus a real
   text-file snapshot encode/decode/restore round trip;
4. a 200,000-action deterministic LCG stress run with an append oracle and
   a per-step cursor-isolation invariant.
-/

open CursorDelivery
open CursorDelivery.Reopen

/-- One acceptance assertion; prints a line and returns whether it held. -/
def check (label : String) (ok : Bool) : IO Bool := do
  if ok then
    IO.println s!"  [PASS] {label}"
    pure true
  else
    IO.eprintln s!"  [FAIL] {label}"
    pure false

/-- Short tag of a read outcome, used to compare two state-machine runs. -/
def outcomeTag : ReadResult Nat → String
  | .delivered _ _ => "delivered"
  | .noData _ => "noData"
  | .cancelled _ => "cancelled"
  | .evicted _ => "evicted"
  | .ahead _ => "ahead"

/-- Cursor position carried by a read outcome. -/
def outcomePos : ReadResult Nat → Nat
  | r => r.cursor.pos

/-- Delivered value of a read outcome, if any. -/
def outcomeValue? : ReadResult Nat → Option Nat
  | .delivered x _ => some x
  | _ => none

/-- Fold accumulator for the fast O(n) stress run: the current system, the
    two readers' delivered lists collected in reverse (cons), and the
    cumulative per-step isolation verdict. -/
structure StressState where
  /-- Current concrete two-reader system. -/
  sys : System Nat RETENTION_CAP
  /-- Reader A deliveries, newest-first while folding. -/
  dA : List Nat := []
  /-- Reader B deliveries, newest-first while folding. -/
  dB : List Nat := []
  /-- Whether every step satisfied the cursor-isolation rule. -/
  iso : Bool := true

/-- The deterministic acceptance script from the delivery plan: three
    appends, A reads twice, B reads three times and then hits `noData`,
    A is cancelled and its next read is rejected, one more append, B reads
    the new event and hits `noData`, then B is cancelled. -/
def demoActs : List (Action Nat) :=
  [ .append 10, .append 20, .append 30
  , .readA, .readA
  , .readB, .readB, .readB
  , .readB
  , .cancelA
  , .readA
  , .append 40
  , .readB
  , .readB
  , .cancelB ]

/-- Fresh zero-position, uncancelled cursor. -/
def demoCursor0 : Cursor := { pos := 0, cancelled := false }

/-- Deterministic concrete initial system (empty bounded log). -/
def demoInitial : System Nat RETENTION_CAP :=
  ⟨Log.empty Nat RETENTION_CAP, demoCursor0, demoCursor0⟩

/-- Matching abstract initial system (empty full history). -/
def demoSpecInitial : Spec.SpecSys Nat RETENTION_CAP :=
  ⟨[], demoCursor0, demoCursor0⟩

-- Compile-time certificates: the exact demo script is an instance of the
-- proved arbitrary-interleaving guarantee, and the million-event cache
-- bound is the proved theorem itself.
example := million_events_cache_is_256

example := Refine.arbitrary_interleaving_reads_original_order
  demoInitial demoSpecInitial
  (Refine.SysRefines.empty demoCursor0 demoCursor0)
  demoActs CAP_POS

/-- Instrumented million-event append loop.  Returns the final log, the
    largest window size observed after any single append, and elapsed
    milliseconds. -/
def millionLoop : IO (Log Nat RETENTION_CAP × Nat × Nat) := do
  let t0 ← IO.monoMsNow
  let init : Log Nat RETENTION_CAP × Nat := (Log.empty Nat RETENTION_CAP, 0)
  let (log, maxSize) :=
    (List.range 1000000).foldl
      (fun (st : Log Nat RETENTION_CAP × Nat) (i : Nat) =>
        let l' := st.1.append i CAP_POS
        (l', max st.2 l'.window.values.size))
      init
  let t1 ← IO.monoMsNow
  pure (log, maxSize, t1 - t0)

def main : IO UInt32 := do
  IO.println "CursorDelivery acceptance suite"
  IO.println s!"retention cap = {RETENTION_CAP} (CAP_POS proves 0 < RETENTION_CAP)"

  let failRef ← IO.mkRef (0 : Nat)
  let check' : String → Bool → IO Unit := fun label ok => do
    let b ← check label ok
    if !b then failRef.modify (· + 1)

  -- ------------------------------------------------------------------
  -- Section 1: million events, cache stays at exactly 256
  -- ------------------------------------------------------------------
  IO.println "\n== [1] Million-event bounded cache =="
  let (mLog, mMax, ms) ← millionLoop
  let mSize := mLog.window.values.size
  let mExpected := (List.range 1000000).drop (1000000 - RETENTION_CAP)
  IO.println s!"  timing: {ms} ms for 1,000,000 appends; max window size = {mMax}"
  check' "max window size across all 1,000,000 appends is 256" (mMax == 256)
  check' "final window size is exactly 256" (mSize == 256)
  check' "total counter is 1,000,000" (mLog.total == 1000000)
  check' "retention base is 999,744" (mLog.base == 999744)
  check' "window equals history.drop 999744" (mLog.window.toList == mExpected)
  check' "window endpoints are 999744 and 999999"
    (mLog.window.toList.head? == some 999744 &&
     mLog.window.toList.getLast? == some 999999)
  let thmLog := appendN (Log.empty Nat RETENTION_CAP) (List.range 1000000) CAP_POS
  check' "verified appendN path also yields size 256"
    (thmLog.window.values.size == 256 && thmLog.total == 1000000)

  -- ------------------------------------------------------------------
  -- Section 2: deterministic two-reader interleaving
  -- ------------------------------------------------------------------
  IO.println "\n== [2] Deterministic two-reader interleaving =="
  let acc := runScript demoInitial demoActs CAP_POS
  check' "reader A delivered exactly [10, 20]" (acc.deliveredA == [10, 20])
  check' "reader B delivered exactly [10, 20, 30, 40]"
    (acc.deliveredB == [10, 20, 30, 40])
  check' "A ends at pos 2 with cancelled flag"
    (acc.sys.a.pos == 2 && acc.sys.a.cancelled == true)
  check' "B ends at pos 4 with cancelled flag"
    (acc.sys.b.pos == 4 && acc.sys.b.cancelled == true)
  check' "one output per action" (acc.outs.length == demoActs.length)

  -- Per-step (A.pos, B.pos) trace: every position change is attributable
  -- to that reader's own successful delivery.
  let traceRes := demoActs.foldl
    (fun (st : System Nat RETENTION_CAP × List (Nat × Nat)) act =>
      let p := step st.1 act CAP_POS
      (p.2, st.2 ++ [(p.2.a.pos, p.2.b.pos)]))
    (demoInitial, [])
  let expectedTrace : List (Nat × Nat) :=
    [(0, 0), (0, 0), (0, 0),
     (1, 0), (2, 0),
     (2, 1), (2, 2), (2, 3), (2, 3),
     (2, 3), (2, 3), (2, 3),
     (2, 4), (2, 4), (2, 4)]
  check' "per-step cursor-position trace matches the expected interleaving"
    (traceRes.2 == expectedTrace)

  let outAt (i : Nat) : Option (StepOut Nat) := acc.outs[i]?
  check' "action 9: B caught up -> readB/noData at pos 3"
    (match outAt 8 with
     | some (.readB (.noData c)) => c.pos == 3
     | _ => false)
  check' "action 10: cancelA records pos 2 and cancelled=true"
    (match outAt 9 with
     | some (.cancelA c) => c.pos == 2 && c.cancelled == true
     | _ => false)
  check' "action 11: cancelled A read returns .cancelled, pos stays 2"
    (match outAt 10 with
     | some (.readA (.cancelled c)) => c.pos == 2 && c.cancelled == true
     | _ => false)
  check' "action 13: B reads appended 40 and advances to pos 4"
    (match outAt 12 with
     | some (.readB (.delivered x c)) => x == 40 && c.pos == 4
     | _ => false)
  check' "action 14: B caught up again -> readB/noData at pos 4"
    (match outAt 13 with
     | some (.readB (.noData c)) => c.pos == 4
     | _ => false)
  check' "action 15: cancelB records pos 4 and cancelled=true"
    (match outAt 14 with
     | some (.cancelB c) => c.pos == 4 && c.cancelled == true
     | _ => false)
  check' "frame: cancelA on a fresh system leaves B's cursor untouched"
    ((step demoInitial .cancelA CAP_POS).2.b == demoInitial.b)
  check' "frame: readB on a fresh system leaves A's cursor untouched"
    ((step demoInitial .readB CAP_POS).2.a == demoInitial.a)

  -- ------------------------------------------------------------------
  -- Section 3: reopen verification and snapshot round trip
  -- ------------------------------------------------------------------
  IO.println "\n== [3] Reopen verification and snapshot round-trip =="
  check' "million log pos 999900: delivers 999900, cursor -> 999901"
    (match mLog.read { pos := 999900 } with
     | .delivered x c => x == 999900 && c.pos == 999901 && c.cancelled == false
     | _ => false)
  check' "million log pos 1000000 (total boundary): noData, pos unchanged"
    (match mLog.read { pos := 1000000 } with
     | .noData c => c.pos == 1000000
     | _ => false)
  check' "million log pos 100 (below base 999744): evicted, pos unchanged"
    (match mLog.read { pos := 100 } with
     | .evicted c => c.pos == 100
     | _ => false)
  check' "million log pos 999744 (base): delivers oldest retained 999744"
    (match mLog.read { pos := 999744 } with
     | .delivered x c => x == 999744 && c.pos == 999745
     | _ => false)
  check' "withinRetention verdicts on the million log"
    (Cursor.withinRetention mLog { pos := 999900 } == true &&
     Cursor.withinRetention mLog { pos := 1000000 } == true &&
     Cursor.withinRetention mLog { pos := 999744 } == true &&
     Cursor.withinRetention mLog { pos := 100 } == false)

  let l300 := appendN (Log.empty Nat RETENTION_CAP) (List.range 300) CAP_POS
  check' "300-event log: total=300, base=44, window size=256"
    (l300.total == 300 && l300.base == 44 && l300.window.values.size == 256)
  let sys300 : System Nat RETENTION_CAP :=
    { log := l300
      a := { pos := 250, cancelled := false }
      b := { pos := 44, cancelled := true } }
  let snap := snapshotOf sys300
  check' "snapshot is WF and captures cap/total/base/entries/both cursors"
    (snap.wfCheck == true &&
     snap.cap == 256 && snap.total == 300 && snap.base == 44 &&
     snap.entries.length == 256 &&
     snap.aPos == 250 && snap.aCancelled == false &&
     snap.bPos == 44 && snap.bCancelled == true)
  let restored := restore snap CAP_POS (snapshotOf_wf sys300)
  check' "restored withinRetention: 250/44/300 live; 0 and 301 rejected"
    (Cursor.withinRetention restored.log { pos := 250 } == true &&
     Cursor.withinRetention restored.log { pos := 44 } == true &&
     Cursor.withinRetention restored.log { pos := 300 } == true &&
     Cursor.withinRetention restored.log { pos := 0 } == false &&
     Cursor.withinRetention restored.log { pos := 301 } == false)
  check' "restored pos 250 delivers 250"
    (match restored.log.read { pos := 250 } with
     | .delivered x c => x == 250 && c.pos == 251
     | _ => false)
  check' "restored pos 44 delivers 44 (oldest retained)"
    (match restored.log.read { pos := 44 } with
     | .delivered x c => x == 44 && c.pos == 45
     | _ => false)
  check' "restored pos 0 is evicted"
    (match restored.log.read { pos := 0 } with
     | .evicted c => c.pos == 0
     | _ => false)

  -- The shared state machine must give identical verdicts on the restored
  -- concrete log and on the view built directly from saved entries.
  let probePositions : List Nat := [0, 44, 100, 250, 299, 300, 301]
  let agree := probePositions.all fun p =>
    let c : Cursor := { pos := p, cancelled := false }
    let r1 := restored.log.read c
    let r2 := readView snap.view c
    outcomeTag r1 == outcomeTag r2 &&
    outcomePos r1 == outcomePos r2 &&
    outcomeValue? r1 == outcomeValue? r2
  check' "restored log reads equal snapshot-view reads at all probe positions" agree
  check' "restore? accepts the in-memory well-formed snapshot"
    ((restore? snap).isSome == true)

  -- Real file round trip through the text codec.
  let text := encodeNatSnapshot snap
  let path : System.FilePath := "/tmp/cursor-delivery-snapshot.txt"
  IO.FS.writeFile path text
  let textBack ← IO.FS.readFile path
  IO.println s!"  snapshot file: {path} ({textBack.length} chars)"
  let decOk :=
    match decodeNatSnapshot textBack with
    | some d =>
      d.cap == 256 && d.total == 300 && d.base == 44 &&
      d.entries == (List.range 300).drop 44 &&
      d.aPos == 250 && d.aCancelled == false &&
      d.bPos == 44 && d.bCancelled == true
    | none => false
  check' "encode -> write -> read -> decode preserves every snapshot field" decOk
  let rtOk :=
    match decodeNatSnapshot textBack with
    | some d =>
      match restore? d with
      | some sys =>
        sys.log.total == 300 &&
        sys.log.window.toList == (List.range 300).drop 44 &&
        sys.a == ({ pos := 250, cancelled := false } : Cursor) &&
        sys.b == ({ pos := 44, cancelled := true } : Cursor) &&
        Cursor.withinRetention sys.log { pos := 250 } == true
      | none => false
    | none => false
  check' "decoded file restores to an equivalent two-reader system" rtOk
  check' "malformed texts are rejected by the decoder"
    ((decodeNatSnapshot "this is not a snapshot\n").isNone == true &&
     (decodeNatSnapshot (snapshotMagic ++ "\ncap=256\n")).isNone == true &&
     (decodeNatSnapshot (snapshotMagic ++ "\ncap=0\ntotal=0\n" ++
       "aPos=0\naCancelled=0\nbPos=0\nbCancelled=0\nentries=\n")).isSome == true)

  -- ------------------------------------------------------------------
  -- Section 4: LCG stress over 200,000 random interleaved actions
  -- ------------------------------------------------------------------
  IO.println "\n== [4] LCG stress: 200,000 random interleaved actions =="
  let nStress := 200000
  let tGen0 ← IO.monoMsNow
  let rec genStress (n : Nat) (seed : UInt64) (nextId : Nat)
      (acts : List (Action Nat)) (oracle : List Nat) :
      List (Action Nat) × List Nat :=
    match n with
    | 0 => (acts.reverse, oracle.reverse)
    | n + 1 =>
      let seed' := seed * 6364136223846793005 + 1442695040888963407
      let r := seed'.toNat % 10
      if r < 3 then
        genStress n seed' (nextId + 1)
          (Action.append nextId :: acts) (nextId :: oracle)
      else if r < 7 then
        genStress n seed' nextId (Action.readA :: acts) oracle
      else
        genStress n seed' nextId (Action.readB :: acts) oracle
  let (stressActs, oracle) := genStress nStress 123456789 0 [] []
  let tGen1 ← IO.monoMsNow
  IO.println (s!"  generated {stressActs.length} actions / {oracle.length} appends " ++
    s!"in {tGen1 - tGen0} ms")
  let sStress : System Nat RETENTION_CAP :=
    ⟨Log.empty Nat RETENTION_CAP, demoCursor0, demoCursor0⟩

  -- Fast O(n) instrumented run over the whole script: step the verified
  -- transition directly, collect deliveries with `::` (reversed once at
  -- the end), and check the isolation rule at every step.  The audited
  -- `runScript` trace runner accumulates `outs` by `++` (chronological
  -- audit list, O(n^2) at 200k) and is therefore exercised on a prefix
  -- below; the formal `runScript_refines` theorem covers it for any list.
  let tRun0 ← IO.monoMsNow
  let stressRes := stressActs.foldl
    (fun (st : StressState) act =>
      let p := step st.sys act CAP_POS
      let s' := p.2
      let dA :=
        match p.1 with
        | .readA (.delivered x _) => x :: st.dA
        | _ => st.dA
      let dB :=
        match p.1 with
        | .readB (.delivered x _) => x :: st.dB
        | _ => st.dB
      let aOk :=
        match p.1 with
        | .readA (.delivered _ c') => c'.pos == st.sys.a.pos + 1
        | .readA r => r.cursor.pos == st.sys.a.pos
        | .cancelA c => c.pos == st.sys.a.pos
        | _ => s'.a.pos == st.sys.a.pos
      let bOk :=
        match p.1 with
        | .readB (.delivered _ c') => c'.pos == st.sys.b.pos + 1
        | .readB r => r.cursor.pos == st.sys.b.pos
        | .cancelB c => c.pos == st.sys.b.pos
        | _ => s'.b.pos == st.sys.b.pos
      { sys := s'
        dA := dA
        dB := dB
        iso := st.iso && aOk && bOk })
    ({ sys := sStress } : StressState)
  let tRun1 ← IO.monoMsNow
  let sFinal := stressRes.sys
  let dA := stressRes.dA.reverse
  let dB := stressRes.dB.reverse
  IO.println (s!"  direct step-run: {tRun1 - tRun0} ms; delivered A={dA.length}, " ++
    s!"B={dB.length}; final cache size={sFinal.log.window.values.size}")
  check' "generator produced exactly 200,000 actions"
    (stressActs.length == nStress)
  check' "oracle is the contiguous append sequence [0, ..., n-1]"
    (oracle == List.range oracle.length)
  check' "A delivered list is the oracle prefix of its delivery count"
    (dA == oracle.take dA.length)
  check' "B delivered list is the oracle prefix of its delivery count"
    (dB == oracle.take dB.length)
  check' "A cursor position equals its own delivery count"
    (sFinal.a.pos == dA.length)
  check' "B cursor position equals its own delivery count"
    (sFinal.b.pos == dB.length)
  check' "stress cache size is exactly min(appends, 256)"
    (sFinal.log.window.values.size == min oracle.length RETENTION_CAP &&
     sFinal.log.window.values.size ≤ RETENTION_CAP)
  check' "per-action cursor isolation holds over all 200,000 stress steps"
    stressRes.iso

  -- The full TraceAcc runner on a 5,000-action prefix must agree with the
  -- direct fold on delivered lists, final cursors and output count.
  let prefixActs := stressActs.take 5000
  let pAcc := runScript sStress prefixActs CAP_POS
  let pRes := prefixActs.foldl
    (fun (st : StressState) act =>
      let p := step st.sys act CAP_POS
      let dA :=
        match p.1 with
        | .readA (.delivered x _) => x :: st.dA
        | _ => st.dA
      let dB :=
        match p.1 with
        | .readB (.delivered x _) => x :: st.dB
        | _ => st.dB
      { st with sys := p.2, dA := dA, dB := dB })
    ({ sys := sStress } : StressState)
  check' "runScript audit trace on 5,000 prefix agrees with direct step fold"
    (pAcc.deliveredA == pRes.dA.reverse &&
     pAcc.deliveredB == pRes.dB.reverse &&
     pAcc.sys.a == pRes.sys.a &&
     pAcc.sys.b == pRes.sys.b &&
     pAcc.outs.length == prefixActs.length)

  let failures ← failRef.get
  IO.println ""
  if failures == 0 then
    IO.println "ALL CHECKS PASSED"
    pure 0
  else
    IO.eprintln s!"{failures} CHECK(S) FAILED"
    pure 1
