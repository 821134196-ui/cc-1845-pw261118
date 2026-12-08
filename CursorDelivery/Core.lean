/-!
# CursorDelivery.Core

Executable model for cancellable sequence reading with a bounded retention
window and two independent reader cursors.

## Index convention

Events are appended to an append-only log.  `Log.total` is the monotone
counter of events ever appended, and event `i` (the `i`-th appended event,
`0`-based) has absolute index `i`.

The execution side keeps only the newest `RETENTION_CAP = 256` events in a
sliding `Window`, oldest first.  A cursor stores `pos`, the absolute index of
the *next* event it wants to read.  The retained interval of positions is

    [Log.base, Log.total]   where `Log.base = total - window.size`
                            (`= total - min total 256`).

A position equal to `total` is live but caught up: the next read returns
`noData` and the cursor does not move.  A position below `base` is evicted:
the event has been dropped and the cursor can no longer be served from the
execution-side cache.

All definitions here are executable; the proof layer in `Spec.lean` and
`Refine.lean` relates them to an unbounded abstract sequence and proves the
order / isolation guarantees over arbitrary interleavings.
-/

namespace CursorDelivery

/-- The execution side retains at most this many newest events. -/
def RETENTION_CAP : Nat := 256

/-- The retention capacity is positive (a full window evicts its oldest slot). -/
theorem CAP_POS : 0 < RETENTION_CAP := by decide

/-- A sliding window holding at most `cap` newest elements, ordered oldest
    first.  The bound is an invariant carried by the structure, so every
    value of this type satisfies `values.size ≤ cap`. -/
structure Window (α : Type) (cap : Nat) where
  /-- Live elements, oldest first.  Its length is always `≤ cap`. -/
  values : Array α
  size_le : values.size ≤ cap
  deriving Repr

namespace Window

/-- The empty window. -/
def empty (α : Type) (cap : Nat) : Window α cap :=
  { values := #[], size_le := by simp }

/-- Append `x` to the window.  While below capacity nothing is dropped; once
    full, the oldest element is removed first (sliding retention). -/
def push (w : Window α cap) (x : α) (hcap : 0 < cap) : Window α cap :=
  if h : w.values.size < cap then
    { values := w.values.push x
      size_le := by
        simp only [Array.size_push]
        omega }
  else
    have hsz : w.values.size = cap := by
      have := w.size_le
      omega
    have hpos : 0 < w.values.size := by omega
    { values := (w.values.eraseIdx 0).push x
      size_le := by
        have h1 : (w.values.eraseIdx 0).size = w.values.size - 1 := by
          simp [Array.size_eraseIdx]
        simp only [Array.size_push, h1]
        omega }

/-- Exact size evolution of `push`: the window grows until it reaches `cap`
    and stays at `cap` afterwards. -/
theorem push_size (w : Window α cap) (x : α) (hcap : 0 < cap) :
    (w.push x hcap).values.size = min (w.values.size + 1) cap := by
  unfold push
  by_cases h : w.values.size < cap
  · rw [dif_pos h]
    simp only [Array.size_push]
    exact (Nat.min_eq_left (by omega : w.values.size + 1 ≤ cap)).symm
  · rw [dif_neg h]
    have hle := w.size_le
    have hsz : w.values.size = cap := by omega
    have he : (w.values.eraseIdx 0).size = w.values.size - 1 := by
      simp [Array.size_eraseIdx]
    simp only [Array.size_push, he, hsz]
    have hm : min (cap + 1) cap = cap := Nat.min_eq_right (by omega)
    rw [hm]
    omega

/-- The logical list view of the window, oldest first. -/
def toList (w : Window α cap) : List α := w.values.toList

end Window

/-- `min (min t c + 1) c = min (t + 1) c`. -/
theorem min_succ_min (t c : Nat) :
    min (min t c + 1) c = min (t + 1) c := by
  by_cases h : t < c
  · have hmc : min t c = t := Nat.min_eq_left (by omega)
    have hl : min (t + 1) c = t + 1 := Nat.min_eq_left (by omega)
    rw [hmc, hl]
  · have hc : c ≤ t := by omega
    have hmc : min t c = c := Nat.min_eq_right hc
    have h1 : min (c + 1) c = c := Nat.min_eq_right (by omega)
    have h2 : min (t + 1) c = c := Nat.min_eq_right (by omega)
    rw [hmc, h1, h2]

/-- Append-only event log with a bounded retention window. -/
structure Log (α : Type) (cap : Nat) where
  /-- The bounded cache of newest events. -/
  window : Window α cap
  /-- Number of events ever appended (absolute-index counter). -/
  total : Nat
  /-- The window contains exactly `min total cap` events. -/
  window_size : window.values.size = min total cap

namespace Log

/-- Empty log. -/
def empty (α : Type) (cap : Nat) : Log α cap :=
  { window := Window.empty α cap
    total := 0
    window_size := by simp [Window.empty] }

/-- Append one event, advancing the absolute counter and sliding the window. -/
def append (l : Log α cap) (x : α) (hcap : 0 < cap) : Log α cap :=
  { window := l.window.push x hcap
    total := l.total + 1
    window_size := by
      rw [Window.push_size, l.window_size]
      exact min_succ_min l.total cap }

/-- Absolute index of the oldest retained event. -/
def base (l : Log α cap) : Nat := l.total - l.window.values.size

/-- `base` is exactly `total - min total cap`. -/
theorem base_eq (l : Log α cap) : l.base = l.total - min l.total cap := by
  simp only [base, l.window_size]

/-- The retention floor never exceeds the log end. -/
theorem base_le_total (l : Log α cap) : l.base ≤ l.total := by
  simp only [base]
  have := l.window_size
  have : l.window.values.size ≤ l.total := by omega
  omega

/-- Look up the event at absolute index `p` in the retained window.
    Returns `none` when `p` is outside the window's current contents. -/
def eventAt? (l : Log α cap) (p : Nat) : Option α :=
  l.window.values[p - l.base]?

end Log

/-- Verdict of cursor verification against the retained interval. -/
inductive CursorStatus where
  /-- `base ≤ pos ≤ total`: the position is inside the retained interval.
      `pos = total` means caught up (next read is empty). -/
  | live
  /-- `pos < base`: the event at the cursor has been evicted. -/
  | evicted
  /-- `pos > total`: the cursor points beyond the end of the log
      (unreachable for cursors produced by the transition system). -/
  | ahead
  deriving DecidableEq, Repr, BEq

/-- Compute the verification verdict from interval bounds. -/
def statusOf (base total pos : Nat) : CursorStatus :=
  if pos < base then .evicted
  else if total < pos then .ahead
  else .live

theorem statusOf_live_of (b t p : Nat) (h1 : b ≤ p) (h2 : p ≤ t) :
    statusOf b t p = .live := by
  unfold statusOf
  have hA : ¬ p < b := by omega
  have hB : ¬ t < p := by omega
  rw [if_neg hA, if_neg hB]

theorem statusOf_evicted_of (b t p : Nat) (h : p < b) :
    statusOf b t p = .evicted := by
  unfold statusOf
  rw [if_pos h]

theorem statusOf_ahead_of (b t p : Nat) (hb : b ≤ t) (h : t < p) :
    statusOf b t p = .ahead := by
  unfold statusOf
  have hA : ¬ p < b := by omega
  rw [if_neg hA, if_pos h]

/-- Inversion: `live` means the position is inside `[base, total]`. -/
theorem statusOf_live_inv {b t p : Nat} (h : statusOf b t p = .live) :
    b ≤ p ∧ p ≤ t := by
  unfold statusOf at h
  by_cases hA : p < b
  · rw [if_pos hA] at h
    injection h
  · by_cases hB : t < p
    · rw [if_neg hA, if_pos hB] at h
      injection h
    · rw [if_neg hA, if_neg hB] at h
      exact ⟨by omega, by omega⟩

/-- Inversion: `evicted` means the position is below `base`. -/
theorem statusOf_evicted_inv {b t p : Nat} (h : statusOf b t p = .evicted) :
    p < b := by
  unfold statusOf at h
  by_cases hA : p < b
  · exact hA
  · by_cases hB : t < p
    · rw [if_neg hA, if_pos hB] at h
      injection h
    · rw [if_neg hA, if_neg hB] at h
      injection h

/-- Inversion: `ahead` means the position is beyond `total` (and at/above
    `base`, as the first guard failed). -/
theorem statusOf_ahead_inv {b t p : Nat} (h : statusOf b t p = .ahead) :
    b ≤ p ∧ t < p := by
  unfold statusOf at h
  by_cases hA : p < b
  · rw [if_pos hA] at h
    injection h
  · by_cases hB : t < p
    · rw [if_neg hA, if_pos hB] at h
      exact ⟨by omega, hB⟩
    · rw [if_neg hA, if_neg hB] at h
      injection h

/-- Verify a cursor position against a log's retention interval. -/
def Log.status (l : Log α cap) (pos : Nat) : CursorStatus :=
  statusOf l.base l.total pos

/-- A reader cursor: the next absolute index to read and a cancellation flag. -/
structure Cursor where
  pos : Nat := 0
  cancelled : Bool := false
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Outcome of one read attempt.  Every constructor carries the cursor that
    should become the reader's new cursor; only `delivered` advances `pos`. -/
inductive ReadResult (α : Type) where
  /-- Data was read at the cursor's index; the cursor moved to `pos + 1`. -/
  | delivered (value : α) (cursor : Cursor)
  /-- No data available (`pos = total`); cursor unchanged. -/
  | noData (cursor : Cursor)
  /-- The reader was cancelled; cursor unchanged. -/
  | cancelled (cursor : Cursor)
  /-- The cursor's position is outside the retention interval; unchanged. -/
  | evicted (cursor : Cursor)
  /-- The cursor points beyond the log end; unchanged. -/
  | ahead (cursor : Cursor)
  deriving Repr

/-- The cursor state resulting from a read outcome. -/
def ReadResult.cursor : ReadResult α → Cursor
  | .delivered _ c => c
  | .noData c => c
  | .cancelled c => c
  | .evicted c => c
  | .ahead c => c

/-- The value delivered by a successful read, if any. -/
def ReadResult.value? : ReadResult α → Option α
  | .delivered x _ => some x
  | _ => none

/-- A read view abstracts a log to the three facts the read state machine
    needs: retention bounds and an index lookup.  The concrete `Log` and the
    abstract unbounded sequence both provide one, which lets the proof layer
    reason about one state machine and transfer the result by refinement. -/
structure ReadView (α : Type) where
  total : Nat
  base : Nat
  get? : Nat → Option α

/-- The cancellable, retention-aware read state machine.  This is the single
    definition shared by the executable log and the abstract sequence model. -/
def readView (v : ReadView α) (c : Cursor) : ReadResult α :=
  if c.cancelled then
    .cancelled c
  else
    match statusOf v.base v.total c.pos with
    | .evicted => .evicted c
    | .ahead => .ahead c
    | .live =>
      if c.pos < v.total then
        match v.get? c.pos with
        | some x => .delivered x { c with pos := c.pos + 1 }
        | none => .evicted c
      else
        .noData c

/-! ### Characterization of `readView`

These lemmas are the only facts the interleaving proof needs about the read
state machine. -/

theorem readView_cancelled_eq (v : ReadView α) (c : Cursor)
    (h : c.cancelled = true) : readView v c = .cancelled c := by
  unfold readView
  simp [h]

theorem readView_noData_eq (v : ReadView α) (c : Cursor)
    (hc : c.cancelled = false) (hb : v.base ≤ c.pos) (ht : c.pos ≤ v.total)
    (heq : c.pos = v.total) : readView v c = .noData c := by
  have hs : statusOf v.base v.total c.pos = .live :=
    statusOf_live_of _ _ _ hb ht
  have hlt : ¬ c.pos < v.total := by omega
  unfold readView
  simp only [hc, Bool.false_eq_true, if_false]
  rw [hs, if_neg hlt]

theorem readView_evicted_eq (v : ReadView α) (c : Cursor)
    (hc : c.cancelled = false) (h : c.pos < v.base) :
    readView v c = .evicted c := by
  have hs : statusOf v.base v.total c.pos = .evicted :=
    statusOf_evicted_of _ _ _ h
  unfold readView
  simp only [hc, Bool.false_eq_true, if_false]
  rw [hs]

theorem readView_ahead_eq (v : ReadView α) (c : Cursor)
    (hc : c.cancelled = false) (hb : v.base ≤ v.total) (h : v.total < c.pos) :
    readView v c = .ahead c := by
  have hs : statusOf v.base v.total c.pos = .ahead :=
    statusOf_ahead_of _ _ _ hb h
  unfold readView
  simp only [hc, Bool.false_eq_true, if_false]
  rw [hs]

theorem readView_delivered_eq (v : ReadView α) (c : Cursor) (x : α)
    (hc : c.cancelled = false) (hb : v.base ≤ c.pos) (hlt : c.pos < v.total)
    (hget : v.get? c.pos = some x) :
    readView v c = .delivered x { c with pos := c.pos + 1 } := by
  have hs : statusOf v.base v.total c.pos = .live :=
    statusOf_live_of _ _ _ hb (by omega)
  unfold readView
  simp only [hc, Bool.false_eq_true, if_false]
  rw [hs, if_pos hlt, hget]

/-- A live cursor whose lookup misses still yields `.evicted` (defensive:
    unreachable for well-formed logs/refined views). -/
theorem readView_live_get_none_eq (v : ReadView α) (c : Cursor)
    (hc : c.cancelled = false) (hbl : v.base ≤ c.pos) (hlt : c.pos < v.total)
    (hg : v.get? c.pos = none) : readView v c = .evicted c := by
  have hs : statusOf v.base v.total c.pos = .live :=
    statusOf_live_of _ _ _ hbl (by omega)
  unfold readView
  simp only [hc, Bool.false_eq_true, if_false]
  rw [hs, if_pos hlt, hg]

/-- Inversion principle: a `.delivered` outcome can only arise from an
    uncancelled, in-range, live cursor whose lookup succeeded, and it advances
    the position by exactly one. -/
theorem readView_delivered_inv (v : ReadView α) (c : Cursor) (x : α)
    (c' : Cursor) (h : readView v c = .delivered x c') :
    c.cancelled = false ∧ c' = { c with pos := c.pos + 1 } ∧
    v.base ≤ c.pos ∧ c.pos < v.total ∧ v.get? c.pos = some x := by
  have hcf : c.cancelled = false := by
    by_cases hc : c.cancelled = true
    · rw [readView_cancelled_eq _ _ hc] at h
      injection h
    · cases hb : c.cancelled <;> simp_all
  -- Reduce the cancelled conditional as a separate equality on the goal
  -- side.  This keeps the cursor update `{ c with pos := c.pos + 1 }`
  -- (which mentions `c.cancelled`) intact in the inversion hypothesis.
  have hred : readView v c =
      (match statusOf v.base v.total c.pos with
       | .evicted => .evicted c
       | .ahead => .ahead c
       | .live =>
         if c.pos < v.total then
           match v.get? c.pos with
           | some y => .delivered y { c with pos := c.pos + 1 }
           | none => .evicted c
         else .noData c) := by
    unfold readView
    simp only [hcf, Bool.false_eq_true, if_false]
  rw [hred] at h
  cases hs : statusOf v.base v.total c.pos with
  | evicted =>
    rw [hs] at h
    dsimp only at h
    injection h
  | ahead =>
    rw [hs] at h
    dsimp only at h
    injection h
  | live =>
    have hbl : v.base ≤ c.pos := (statusOf_live_inv hs).1
    rw [hs] at h
    dsimp only at h
    by_cases hlt : c.pos < v.total
    · rw [if_pos hlt] at h
      cases hg : v.get? c.pos with
      | none =>
        rw [hg] at h
        simp only at h
        injection h
      | some y =>
        rw [hg] at h
        dsimp only at h
        injection h with hy hc'
        -- `cases hg` generalizes the goal's last conjunct to `some y = some x`.
        exact ⟨hcf, hc'.symm, hbl, hlt, congrArg Option.some hy⟩
    · rw [if_neg hlt] at h
      injection h

/-- Congruence: two views with equal bounds and agreeing lookups on the live
    index range produce identical read outcomes. -/
theorem readView_congr (v w : ReadView α) (c : Cursor)
    (ht : v.total = w.total) (hb : v.base = w.base)
    (hget : ∀ p, v.base ≤ p → p < v.total → v.get? p = w.get? p) :
    readView v c = readView w c := by
  by_cases hc : c.cancelled = true
  · simp [readView_cancelled_eq v c hc, readView_cancelled_eq w c hc]
  · have hcf : c.cancelled = false := by
      cases hb2 : c.cancelled <;> simp_all
    unfold readView
    simp only [hcf, Bool.false_eq_true, if_false]
    rw [hb, ht]
    cases hs : statusOf w.base w.total c.pos with
    | evicted => simp [hs]
    | ahead => simp [hs]
    | live =>
      simp only [hs]
      by_cases hlt : c.pos < w.total
      · simp only [if_pos hlt]
        have hbl : w.base ≤ c.pos := (statusOf_live_inv hs).1
        have hg : v.get? c.pos = w.get? c.pos :=
          hget c.pos (hb ▸ hbl) (ht ▸ hlt)
        rw [hg]
      · simp only [if_neg hlt]

/-- Read from a concrete bounded log with a reader cursor. -/
def Log.read (l : Log α cap) (c : Cursor) : ReadResult α :=
  readView { total := l.total, base := l.base, get? := l.eventAt? } c

/-- For any outcome other than `.delivered`, the returned cursor keeps the
    input position: cancellation, `noData`, `evicted` and `ahead` all leave
    `pos` unchanged.  `hbt : v.base ≤ v.total` holds for every well-formed
    view (both the bounded `Log` view and the abstract sequence view). -/
theorem readView_nonDelivered_pos (v : ReadView α) (c : Cursor)
    (hbt : v.base ≤ v.total) (r : ReadResult α)
    (h : readView v c = r)
    (hnd : ∀ (x : α) (c' : Cursor), r ≠ .delivered x c') :
    r.cursor.pos = c.pos := by
  by_cases hct : c.cancelled = true
  · have heq := readView_cancelled_eq v c hct
    have hr : r = .cancelled c := h ▸ heq
    rw [hr]
    rfl
  · have hcf : c.cancelled = false := by cases hb : c.cancelled <;> simp_all
    cases hs : statusOf v.base v.total c.pos with
    | evicted =>
      have heq := readView_evicted_eq v c hcf (statusOf_evicted_inv hs)
      have hr : r = .evicted c := h ▸ heq
      rw [hr]
      rfl
    | ahead =>
      have heq := readView_ahead_eq v c hcf hbt (statusOf_ahead_inv hs).2
      have hr : r = .ahead c := h ▸ heq
      rw [hr]
      rfl
    | live =>
      have hinv := statusOf_live_inv hs
      by_cases hlt : c.pos < v.total
      · by_cases hg : v.get? c.pos = none
        · have heq := readView_live_get_none_eq v c hcf hinv.1 hlt hg
          have hr : r = .evicted c := h ▸ heq
          rw [hr]
          rfl
        · have hsome : ∃ y, v.get? c.pos = some y := by
            cases hgo : v.get? c.pos with
            | none => exact absurd hgo hg
            | some y => exact ⟨y, rfl⟩
          obtain ⟨y, hy⟩ := hsome
          have heq := readView_delivered_eq v c y hcf hinv.1 hlt hy
          have hcontra : r = .delivered y { c with pos := c.pos + 1 } := h ▸ heq
          exact False.elim (hnd y _ hcontra)
      · have heq := readView_noData_eq v c hcf hinv.1 hinv.2 (by omega)
        have hr : r = .noData c := h ▸ heq
        rw [hr]
        rfl

/-- Cancel a reader: set its flag without touching its position. -/
def cancelCursor (c : Cursor) : Cursor :=
  { c with cancelled := true }

/-- The two-reader system state.  Readers `a` and `b` own independent
    cursors; the log is shared and append-only. -/
structure System (α : Type) (cap : Nat) where
  log : Log α cap
  a : Cursor
  b : Cursor

/-- One primitive action in an arbitrary two-reader interleaving. -/
inductive Action (α : Type) where
  /-- Append an event to the shared log. -/
  | append (x : α)
  /-- Reader `a` attempts one read. -/
  | readA
  /-- Reader `b` attempts one read. -/
  | readB
  /-- Cancel reader `a`. -/
  | cancelA
  /-- Cancel reader `b`. -/
  | cancelB
  deriving Repr

/-- The externally observable outcome of one action. -/
inductive StepOut (α : Type) where
  | appended (total : Nat)
  | readA (result : ReadResult α)
  | readB (result : ReadResult α)
  | cancelA (cursor : Cursor)
  | cancelB (cursor : Cursor)
  deriving Repr

/-- One transition of the concrete two-reader system.

    The update is pointwise: an action targeting reader `a` only replaces
    `System.a` (and an append only replaces `System.log`); reader `b`'s cursor
    is syntactically untouched, and symmetrically. -/
def step (s : System α cap) : Action α → (hcap : 0 < cap) → StepOut α × System α cap
  | .append x, hcap =>
    let l := s.log.append x hcap
    (.appended l.total, { s with log := l })
  | .readA, _ =>
    let r := s.log.read s.a
    (.readA r, { s with a := r.cursor })
  | .readB, _ =>
    let r := s.log.read s.b
    (.readB r, { s with b := r.cursor })
  | .cancelA, _ =>
    let c := cancelCursor s.a
    (.cancelA c, { s with a := c })
  | .cancelB, _ =>
    let c := cancelCursor s.b
    (.cancelB c, { s with b := c })

/-- Accumulator for running a whole script: the final system, every action's
    output in order, and the values successfully delivered to each reader in
    delivery order. -/
structure TraceAcc (α : Type) (cap : Nat) where
  sys : System α cap
  outs : List (StepOut α) := []
  deliveredA : List α := []
  deliveredB : List α := []

/-- Advance a trace accumulator by one action, collecting delivered values. -/
def advanceTrace (acc : TraceAcc α cap) (act : Action α) (hcap : 0 < cap) :
    TraceAcc α cap :=
  let p := step acc.sys act hcap
  { sys := p.2
    outs := acc.outs ++ [p.1]
    deliveredA :=
      match p.1 with
      | .readA (.delivered x _) => acc.deliveredA ++ [x]
      | _ => acc.deliveredA
    deliveredB :=
      match p.1 with
      | .readB (.delivered x _) => acc.deliveredB ++ [x]
      | _ => acc.deliveredB }

/-- Run an arbitrary script of actions (an arbitrary interleaving of the
    two readers and appends) from an initial system. -/
def runScript (s : System α cap) (acts : List (Action α)) (hcap : 0 < cap) :
    TraceAcc α cap :=
  acts.foldl (fun acc act => advanceTrace acc act hcap) { sys := s }

/-! ## Basic frame and no-advance lemmas

These are the operational heart of the cursor-isolation requirement: each
cursor field is modified only by its own targeting action, and cancellation
or a data-less read leaves the position fixed. -/

section FrameLemmas

variable (s : System α cap) (hcap : 0 < cap)

@[simp] theorem step_readA_preserves_b : (step s .readA hcap).2.b = s.b := rfl

@[simp] theorem step_cancelA_preserves_b : (step s .cancelA hcap).2.b = s.b := rfl

@[simp] theorem step_readB_preserves_a : (step s .readB hcap).2.a = s.a := rfl

@[simp] theorem step_cancelB_preserves_a : (step s .cancelB hcap).2.a = s.a := rfl

@[simp] theorem step_append_preserves_a (x : α) :
    (step s (.append x) hcap).2.a = s.a := rfl

@[simp] theorem step_append_preserves_b (x : α) :
    (step s (.append x) hcap).2.b = s.b := rfl

/-- Cancelling reader `a` changes only its flag; its position is unchanged. -/
theorem step_cancelA_pos :
    ((step s .cancelA hcap).2.a).pos = s.a.pos := rfl

theorem step_cancelA_flag :
    ((step s .cancelA hcap).2.a).cancelled = true := rfl

/-- A read on a cancelled cursor returns `.cancelled` and keeps the position. -/
theorem read_cancelled_result (l : Log α cap) (c : Cursor)
    (h : c.cancelled = true) : l.read c = .cancelled c :=
  readView_cancelled_eq _ c h

theorem read_cancelled_pos (l : Log α cap) (c : Cursor)
    (h : c.cancelled = true) : (l.read c).cursor.pos = c.pos := by
  rw [read_cancelled_result l c h]
  rfl

/-- A caught-up live cursor (`pos = total`) gets `.noData` and does not move. -/
theorem read_noData_result (l : Log α cap) (c : Cursor)
    (hc : c.cancelled = false) (hlive : l.status c.pos = .live)
    (heq : c.pos = l.total) : l.read c = .noData c := by
  have hbounds := statusOf_live_inv hlive
  exact readView_noData_eq _ c hc hbounds.1 hbounds.2 heq

theorem read_noData_pos (l : Log α cap) (c : Cursor)
    (hc : c.cancelled = false) (hlive : l.status c.pos = .live)
    (heq : c.pos = l.total) : (l.read c).cursor.pos = c.pos := by
  rw [read_noData_result l c hc hlive heq]
  rfl

/-- An evicted cursor gets `.evicted` and does not move. -/
theorem read_evicted_result (l : Log α cap) (c : Cursor)
    (hc : c.cancelled = false) (hev : l.status c.pos = .evicted) :
    l.read c = .evicted c := by
  have h : c.pos < l.base := statusOf_evicted_inv hev
  exact readView_evicted_eq _ c hc h

theorem read_evicted_pos (l : Log α cap) (c : Cursor)
    (hc : c.cancelled = false) (hev : l.status c.pos = .evicted) :
    (l.read c).cursor.pos = c.pos := by
  rw [read_evicted_result l c hc hev]
  rfl

/-- A successful read delivers exactly the event at the cursor's absolute
    index and advances the position by exactly one. -/
theorem read_delivered_result (l : Log α cap) (c : Cursor) (x : α)
    (hc : c.cancelled = false) (hlive : l.status c.pos = .live)
    (hlt : c.pos < l.total) (hget : l.eventAt? c.pos = some x) :
    l.read c = .delivered x { c with pos := c.pos + 1 } := by
  have hb : l.base ≤ c.pos := (statusOf_live_inv hlive).1
  exact readView_delivered_eq _ c x hc hb hlt hget

end FrameLemmas

/-! ## Retention verification -/

/-- `live` iff the position lies in the retained interval `[base, total]`. -/
theorem status_live_iff (l : Log α cap) (p : Nat) :
    l.status p = .live ↔ l.base ≤ p ∧ p ≤ l.total := by
  simp only [Log.status]
  constructor
  · exact statusOf_live_inv
  · rintro ⟨h1, h2⟩
    exact statusOf_live_of _ _ _ h1 h2

/-- `evicted` iff the position is strictly below the retained oldest index. -/
theorem status_evicted_iff (l : Log α cap) (p : Nat) :
    l.status p = .evicted ↔ p < l.base := by
  simp only [Log.status]
  constructor
  · exact statusOf_evicted_inv
  · exact statusOf_evicted_of _ _ _

/-- `ahead` iff the position is strictly beyond the log end. -/
theorem status_ahead_iff (l : Log α cap) (p : Nat) :
    l.status p = .ahead ↔ l.total < p := by
  simp only [Log.status]
  constructor
  · intro h
    exact (statusOf_ahead_inv h).2
  · intro h
    exact statusOf_ahead_of l.base l.total p l.base_le_total h

/-- Executable retention check for a cursor after reopening: `true` exactly
    when the cursor position lies in `[Log.base, Log.total]`. -/
def Cursor.withinRetention (l : Log α cap) (c : Cursor) : Bool :=
  match l.status c.pos with
  | .live => true
  | .evicted | .ahead => false

theorem Cursor.withinRetention_iff (l : Log α cap) (c : Cursor) :
    c.withinRetention l = true ↔ l.base ≤ c.pos ∧ c.pos ≤ l.total := by
  unfold Cursor.withinRetention
  cases hs : l.status c.pos with
  | live =>
    have hb := (status_live_iff l c.pos).mp hs
    exact ⟨fun _ => hb, fun _ => rfl⟩
  | evicted =>
    have hp : c.pos < l.base := (status_evicted_iff l c.pos).mp hs
    have hn : ¬ (l.base ≤ c.pos ∧ c.pos ≤ l.total) := by omega
    simp [hn]
  | ahead =>
    have ht : l.total < c.pos := (status_ahead_iff l c.pos).mp hs
    have hn : ¬ (l.base ≤ c.pos ∧ c.pos ≤ l.total) := by omega
    simp [hn]

/-- Structural cache bound: every window obeys the capacity cap. -/
theorem Window.size_le_cap (w : Window α cap) : w.values.size ≤ cap := w.size_le

theorem Log.window_size_le (l : Log α cap) : l.window.values.size ≤ cap :=
  l.window.size_le

/-! ## Repeated appends and the million-event bound -/

/-- Fold `Log.append` over a list of events. -/
def appendN (l : Log α cap) (xs : List α) (hcap : 0 < cap) : Log α cap :=
  xs.foldl (fun l x => l.append x hcap) l

/-- Exact window size after appending a whole list: the window holds the
    newest `min (l.total + xs.length) cap` events. -/
theorem appendN_window_size (l : Log α cap) (xs : List α) (hcap : 0 < cap) :
    (appendN l xs hcap).window.values.size = min (l.total + xs.length) cap := by
  induction xs generalizing l with
  | nil =>
    simp only [appendN, List.foldl_nil, List.length_nil, Nat.add_zero]
    exact l.window_size
  | cons x xs ih =>
    have hfold : appendN l (x :: xs) hcap = appendN (l.append x hcap) xs hcap := by
      simp only [appendN, List.foldl_cons]
    rw [hfold, ih (l.append x hcap)]
    simp only [List.length_cons]
    have htot : (l.append x hcap).total = l.total + 1 := rfl
    rw [htot]
    omega

/-- Starting from the empty log, appending `n` events leaves exactly
    `min n cap` items in the execution-side cache — never more than `cap`. -/
theorem appendN_empty_size (xs : List α) (hcap : 0 < cap) :
    (appendN (Log.empty α cap) xs hcap).window.values.size =
      min xs.length cap := by
  rw [appendN_window_size]
  simp [Log.empty]

/-- The concrete million-event instance used by the executable benchmark:
    processing `1,000,000` events through the verified append function leaves
    exactly the newest `256` items in the cache. -/
theorem million_events_cache_is_256 :
    (appendN (Log.empty Nat RETENTION_CAP) (List.range 1000000) CAP_POS).window.values.size
      = 256 := by
  rw [appendN_empty_size]
  simp [List.length_range, RETENTION_CAP]
  decide

end CursorDelivery
