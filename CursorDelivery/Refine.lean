import CursorDelivery.Core
import CursorDelivery.Spec

/-!
# CursorDelivery.Refine

Simulation refinement between the executable bounded system and the abstract
unbounded model.

`LogRefines cap l h` relates a concrete `Core.Log` (a sliding window of at
most `cap` newest events) to the full append history `h : List α`:

* `l.total = h.length` — the append counter is the history length;
* `l.window.toList = h.drop l.base` — the retained window, oldest first, is
  exactly the history suffix beginning at the retention floor
  `l.base = total - min total cap`.

`SysRefines` adds equality of the two independent cursors.  The one-step
simulation `step_refines` shows every concrete action produces the same
observable output as `Spec.specStep` and preserves the relation; lifting it
over a fold gives `runScript_refines`.  Combining that with
`Spec.specScript_order` yields `arbitrary_interleaving_reads_original_order`,
the order/isolation guarantee for the **executable** implementation over
*every* action interleaving.
-/

namespace CursorDelivery.Refine

open CursorDelivery.Spec

variable {α : Type} {cap : Nat}

/-! ### Log refinement: the sliding window is the history suffix -/

/-- `LogRefines cap l h`: the bounded concrete log's counter and window agree
    with the unbounded history `h`. -/
structure LogRefines (cap : Nat) (l : Log α cap) (h : List α) : Prop where
  /-- Concrete append counter equals the abstract history length. -/
  total_eq : l.total = h.length
  /-- The window list (oldest first) is the history suffix at `l.base`. -/
  window_eq : l.window.toList = h.drop l.base

namespace LogRefines

/-- The concrete retention floor equals the abstract convention
    `history.length - min history.length cap`. -/
theorem base_eq (R : LogRefines cap l h) :
    l.base = h.length - min h.length cap := by
  rw [Log.base_eq, R.total_eq]

/-- Lookup agreement on the live retained interval: for
    `l.base ≤ p < l.total`, the concrete window lookup at absolute index `p`
    is exactly the full-history lookup `h[p]?`. -/
theorem eventAt?_eq (R : LogRefines cap l h) (p : Nat)
    (hp : l.base ≤ p) (_hpt : p < l.total) :
    l.eventAt? p = h[p]? := by
  unfold Log.eventAt?
  rw [← Array.getElem?_toList]
  have hw : l.window.values.toList = h.drop l.base := R.window_eq
  rw [hw, List.getElem?_drop]
  have hidx : l.base + (p - l.base) = p := by omega
  rw [hidx]

/-- The concrete log's read view and the abstract spec view have equal
    bounds and agreeing lookups on the live range, so the shared state machine
    returns the same outcome for the same cursor. -/
theorem read_eq (R : LogRefines cap l h) (σ : SpecSys α cap)
    (hhist : σ.hist = h) (c : Cursor) :
    l.read c = readView (view σ) c := by
  have ht : l.total = (view σ).total := by
    simp only [view]
    rw [R.total_eq, hhist]
  have hb : l.base = (view σ).base := by
    simp only [view]
    rw [R.base_eq, hhist]
  have hget : ∀ p, l.base ≤ p → p < l.total → l.eventAt? p = (view σ).get? p := by
    intro p hp hpt
    simp only [view]
    rw [hhist]
    exact R.eventAt?_eq p hp hpt
  exact readView_congr
    { total := l.total, base := l.base, get? := l.eventAt? }
    (view σ) c ht hb hget

end LogRefines

/-- List-view equation for one `Window.push`: below capacity the array grows;
    once full, slot `0` (the oldest) is erased before the new element is
    pushed. -/
theorem Window.push_toList_eq (w : Window α cap) (x : α) (hcap : 0 < cap) :
    (w.push x hcap).toList =
      if w.values.size < cap then w.values.toList ++ [x]
      else w.values.toList.eraseIdx 0 ++ [x] := by
  unfold Window.push
  by_cases h : w.values.size < cap
  · rw [dif_pos h, if_pos h]
    simp only [Window.toList]
    rw [Array.push_toList]
  · rw [dif_neg h, if_neg h]
    have hpos : 0 < w.values.size := by
      have := w.size_le
      omega
    simp only [Window.toList, Array.push_toList, Array.toList_eraseIdx]

/-- Appending one event preserves the refinement: the new history is
    `h ++ [x]` and the new window is its suffix at the new retention floor.
    The proof splits on whether the history was still below capacity (window
    grows, base stays `0`) or already full (oldest slot evicted, base advances
    by one). -/
theorem LogRefines.append_refines (R : LogRefines cap l h) (x : α)
    (hcap : 0 < cap) :
    LogRefines cap (l.append x hcap) (h ++ [x]) := by
  constructor
  · show (l.append x hcap).total = (h ++ [x]).length
    have htot : (l.append x hcap).total = l.total + 1 := rfl
    rw [htot, R.total_eq]
    simp [List.length_append, List.length_singleton]
  · have hws : l.window.values.toList = h.drop l.base := R.window_eq
    have hsize : l.window.values.size = min h.length cap := by
      rw [l.window_size, R.total_eq]
    have hbl : l.base = h.length - min h.length cap := R.base_eq
    have hwin : (l.append x hcap).window.toList =
        (if l.window.values.size < cap then l.window.values.toList ++ [x]
         else l.window.values.toList.eraseIdx 0 ++ [x]) :=
      Window.push_toList_eq l.window x hcap
    have hbase : (l.append x hcap).base =
        (if h.length < cap then 0 else h.length - cap + 1) := by
      simp only [Log.base, Log.append]
      rw [Window.push_size l.window x hcap, l.window_size,
        min_succ_min l.total cap, R.total_eq]
      by_cases hn : h.length < cap
      · rw [if_pos hn, Nat.min_eq_left (by omega : h.length + 1 ≤ cap)]
        omega
      · rw [if_neg hn, Nat.min_eq_right (by omega : cap ≤ h.length + 1)]
        omega
    rw [hwin, hbase]
    by_cases hn : h.length < cap
    · -- Below capacity: nothing is evicted; the floor stays at index 0.
      have hmin : min h.length cap = h.length := Nat.min_eq_left (by omega)
      have hsz : l.window.values.size = h.length := by rw [hsize, hmin]
      have hcond : l.window.values.size < cap := by omega
      rw [if_pos hn, if_pos hcond]
      have hlb0 : l.base = 0 := by rw [hbl, hmin]; omega
      rw [hws, hlb0]
      simp only [List.drop_zero]
    · -- Full: the oldest event is evicted; the floor advances by one and the
      -- appended list suffix gains the new last element.
      have hnc : cap ≤ h.length := by omega
      have hmin : min h.length cap = cap := Nat.min_eq_right hnc
      have hsz : l.window.values.size = cap := by rw [hsize, hmin]
      have hcond : ¬ l.window.values.size < cap := by omega
      rw [if_neg hn, if_neg hcond]
      have hlb : l.base = h.length - cap := by rw [hbl, hmin]
      have herase : l.window.values.toList.eraseIdx 0 =
          h.drop (h.length - cap + 1) := by
        rw [List.eraseIdx_zero, ← List.drop_one, hws, hlb, List.drop_drop]
      rw [herase]
      have hi : h.length - cap + 1 ≤ h.length := by omega
      rw [List.drop_append_of_le_length hi]

/-! ### System refinement and the one-step simulation -/

/-- Relation between a concrete two-reader system and an abstract one: the
    logs refine and both cursors are exactly equal. -/
structure SysRefines (cap : Nat) (s : System α cap) (σ : SpecSys α cap) : Prop where
  /-- The bounded concrete log refines the full abstract history. -/
  log : LogRefines cap s.log σ.hist
  /-- Reader `a` starts/is at the same cursor. -/
  a_eq : s.a = σ.a
  /-- Reader `b` starts/is at the same cursor. -/
  b_eq : s.b = σ.b

/-- The empty concrete system (empty window, total `0`) refines the empty
    abstract history with the same cursors. -/
theorem SysRefines.empty (ca cb : Cursor) :
    SysRefines cap
      (⟨Log.empty α cap, ca, cb⟩ : System α cap)
      (⟨[], ca, cb⟩ : SpecSys α cap) :=
  ⟨{ total_eq := rfl
     window_eq := by simp [Log.empty, Window.empty, Window.toList] },
   rfl, rfl⟩

/-- One-step simulation: for every action, the concrete and abstract steps
    emit the same `StepOut` and their successor systems are still related.
    This covers all five actions and all five read outcomes. -/
theorem step_refines (s : System α cap) (σ : SpecSys α cap)
    (hR : SysRefines cap s σ) (act : Action α) (hcap : 0 < cap) :
    (step s act hcap).1 = (specStep σ act).1 ∧
    SysRefines cap (step s act hcap).2 (specStep σ act).2 := by
  cases act with
  | append x =>
    have hlog : LogRefines cap (s.log.append x hcap) (σ.hist ++ [x]) :=
      hR.log.append_refines x hcap
    constructor
    · simp only [step, specStep, hlog.total_eq, List.length_append,
        List.length_singleton]
    · exact ⟨hlog, hR.a_eq, hR.b_eq⟩
  | readA =>
    have hread0 : s.log.read σ.a = readView (view σ) σ.a :=
      hR.log.read_eq σ rfl σ.a
    have hread : s.log.read s.a = readView (view σ) σ.a := by
      rw [hR.a_eq]
      exact hread0
    constructor
    · simp only [step, specStep, hread]
    · refine' ⟨_, _, _⟩
      · simp only [step, specStep]
        exact hR.log
      · simp only [step, specStep, hread]
      · simp only [step, specStep]
        exact hR.b_eq
  | readB =>
    have hread0 : s.log.read σ.b = readView (view σ) σ.b :=
      hR.log.read_eq σ rfl σ.b
    have hread : s.log.read s.b = readView (view σ) σ.b := by
      rw [hR.b_eq]
      exact hread0
    constructor
    · simp only [step, specStep, hread]
    · refine' ⟨_, _, _⟩
      · simp only [step, specStep]
        exact hR.log
      · simp only [step, specStep]
        exact hR.a_eq
      · simp only [step, specStep, hread]
  | cancelA =>
    constructor
    · simp only [step, specStep, hR.a_eq]
    · refine' ⟨_, _, _⟩
      · simp only [step, specStep]
        exact hR.log
      · simp only [step, specStep, hR.a_eq]
      · simp only [step, specStep]
        exact hR.b_eq
  | cancelB =>
    constructor
    · simp only [step, specStep, hR.b_eq]
    · refine' ⟨_, _, _⟩
      · simp only [step, specStep]
        exact hR.log
      · simp only [step, specStep]
        exact hR.a_eq
      · simp only [step, specStep, hR.b_eq]

/-! ### Trace-level refinement over arbitrary scripts -/

/-- Refinement of whole trace accumulators: related final systems, identical
    observable output lists, and identical per-reader delivered lists. -/
structure AccRefines (cap : Nat) (acc : TraceAcc α cap)
    (sacc : SpecTraceAcc α cap) : Prop where
  /-- The two final systems simulate each other. -/
  sys : SysRefines cap acc.sys sacc.sys
  /-- Every action's observable output is the same, in order. -/
  outs_eq : acc.outs = sacc.outs
  /-- Reader `a` collected exactly the same values. -/
  deliveredA_eq : acc.deliveredA = sacc.deliveredA
  /-- Reader `b` collected exactly the same values. -/
  deliveredB_eq : acc.deliveredB = sacc.deliveredB

/-- One trace-advance preserves `AccRefines`. -/
theorem advanceTrace_refines (acc : TraceAcc α cap)
    (sacc : SpecTraceAcc α cap) (h : AccRefines cap acc sacc)
    (act : Action α) (hcap : 0 < cap) :
    AccRefines cap (advanceTrace acc act hcap) (specAdvance sacc act) := by
  have hstep := step_refines acc.sys sacc.sys h.sys act hcap
  have hout : (step acc.sys act hcap).1 = (specStep sacc.sys act).1 := hstep.1
  have hsys : SysRefines cap (step acc.sys act hcap).2
      (specStep sacc.sys act).2 := hstep.2
  refine' ⟨_, _, _, _⟩
  · simp only [advanceTrace, Spec.specAdvance]
    exact hsys
  · simp only [advanceTrace, Spec.specAdvance]
    rw [h.outs_eq, hout]
  · simp only [advanceTrace, Spec.specAdvance, hout, h.deliveredA_eq]
    rfl
  · simp only [advanceTrace, Spec.specAdvance, hout, h.deliveredB_eq]
    rfl

/-- **Script-level simulation**: running any action list (any interleaving) on
    the executable system yields an accumulator refining the abstract run. -/
theorem runScript_refines (s0 : System α cap) (σ0 : SpecSys α cap)
    (h0 : SysRefines cap s0 σ0) (acts : List (Action α)) (hcap : 0 < cap) :
    AccRefines cap (runScript s0 acts hcap) (specScript σ0 acts) := by
  have hfold : ∀ (acts : List (Action α)) (acc : TraceAcc α cap)
      (sacc : SpecTraceAcc α cap), AccRefines cap acc sacc →
      AccRefines cap
        (acts.foldl (fun acc act => advanceTrace acc act hcap) acc)
        (acts.foldl (fun acc act => specAdvance acc act) sacc) := by
    intro acts
    induction acts with
    | nil => intro acc sacc h; exact h
    | cons act rest ih =>
      intro acc sacc h
      simp only [List.foldl_cons]
      exact ih (advanceTrace acc act hcap) (specAdvance sacc act)
        (advanceTrace_refines acc sacc h act hcap)
  unfold runScript Spec.specScript
  exact hfold acts { sys := s0 } { sys := σ0 }
    { sys := h0, outs_eq := rfl, deliveredA_eq := rfl, deliveredB_eq := rfl }

/-! ### Headline guarantee for the executable system -/

/-- **Arbitrary-interleaving order and isolation theorem for the delivered
    implementation.**

    For *any* script `acts` — any interleaving of the two readers' reads and
    cancels with appends — starting from related initial states with possibly
    different reader positions:

    1. the executable run's delivered lists are exactly the abstract model's;
    2. each concrete cursor position is its own initial position plus its own
       number of deliveries (so cancel/empty/evicted/other-reader actions never
       move it);
    3. the `i`-th delivered value of each reader is the event at absolute
       index `initialPos + i` of the complete append history — consecutive
       indices in original append order, with no gap and no duplicate.

    The proof transfers `Spec.specScript_order` through `runScript_refines`. -/
theorem arbitrary_interleaving_reads_original_order
    (s0 : System α cap) (σ0 : SpecSys α cap)
    (h0 : SysRefines cap s0 σ0) (acts : List (Action α)) (hcap : 0 < cap) :
    (runScript s0 acts hcap).deliveredA = (specScript σ0 acts).deliveredA ∧
    (runScript s0 acts hcap).deliveredB = (specScript σ0 acts).deliveredB ∧
    (runScript s0 acts hcap).sys.a.pos =
      s0.a.pos + (runScript s0 acts hcap).deliveredA.length ∧
    (∀ i : Nat, i < (runScript s0 acts hcap).deliveredA.length →
      (runScript s0 acts hcap).deliveredA[i]? =
        (specScript σ0 acts).sys.hist[s0.a.pos + i]?) ∧
    (runScript s0 acts hcap).sys.b.pos =
      s0.b.pos + (runScript s0 acts hcap).deliveredB.length ∧
    (∀ i : Nat, i < (runScript s0 acts hcap).deliveredB.length →
      (runScript s0 acts hcap).deliveredB[i]? =
        (specScript σ0 acts).sys.hist[s0.b.pos + i]?) := by
  have hR := runScript_refines s0 σ0 h0 acts hcap
  have hord := specScript_order σ0 acts
  obtain ⟨hpa, hma, hpb, hmb⟩ := hord
  have hAE := hR.deliveredA_eq
  have hBE := hR.deliveredB_eq
  have hapos := hR.sys.a_eq
  have hbpos := hR.sys.b_eq
  have h0a := h0.a_eq
  have h0b := h0.b_eq
  refine' ⟨hAE, hBE, _, _, _, _⟩
  · rw [hapos, hpa, ← hAE, h0a]
  · intro i hi
    rw [hAE] at hi ⊢
    rw [hma i hi, h0a]
  · rw [hbpos, hpb, ← hBE, h0b]
  · intro i hi
    rw [hBE] at hi ⊢
    rw [hmb i hi, h0b]

/-- Script-level cursor isolation as a standalone statement: over any
    interleaving, each cursor moves only by its own successful deliveries.
    Together with the one-step frame lemmas in `Core`
    (`step_readA_preserves_b`, `step_cancelA_preserves_b`, ...) and the
    non-delivery position lemmas (`read_noData_pos`, `read_cancelled_pos`,
    `read_evicted_pos`, `readView_nonDelivered_pos`), this is the formal
    guarantee that one reader's cancellation or empty read cannot advance
    the other reader's cursor. -/
theorem arbitrary_interleaving_cursor_isolation
    (s0 : System α cap) (σ0 : SpecSys α cap)
    (h0 : SysRefines cap s0 σ0) (acts : List (Action α)) (hcap : 0 < cap) :
    (runScript s0 acts hcap).sys.a.pos =
        s0.a.pos + (runScript s0 acts hcap).deliveredA.length ∧
    (runScript s0 acts hcap).sys.b.pos =
        s0.b.pos + (runScript s0 acts hcap).deliveredB.length :=
  ⟨(arbitrary_interleaving_reads_original_order s0 σ0 h0 acts hcap).2.2.1,
   (arbitrary_interleaving_reads_original_order s0 σ0 h0 acts hcap).2.2.2.2.1⟩

end CursorDelivery.Refine
