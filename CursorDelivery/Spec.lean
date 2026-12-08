import CursorDelivery.Core

/-!
# CursorDelivery.Spec

Abstract unbounded sequence model and the arbitrary-interleaving order proof.

The executable `CursorDelivery.Core` keeps only the newest `256` events.  This
module defines the *ideal* system: the complete append history `hist : List α`
is retained forever, and both readers use the very same `readView` state
machine as the concrete system (through a view whose bounds follow the same
`[total - min total cap, total]` convention).

The central result is `specScript_good`: for **every** list of actions — i.e.
every arbitrary interleaving of the two readers' reads/cancels and of
appends — each reader's collected deliveries are exactly the history entries at
the consecutive absolute indices starting from its initial cursor, and its
position is `initialPos + number_of_deliveries`.  Cancellation, empty reads,
evicted reads and the other reader's actions never contribute a delivery and
never move the position.

`CursorDelivery.Refine` shows the concrete bounded system simulates this model,
so the guarantee transfers to the executable implementation.
-/

namespace CursorDelivery.Spec

/-- Abstract two-reader system with the full append history. -/
structure SpecSys (α : Type) (cap : Nat) where
  /-- Every event ever appended, oldest first; index `i` is absolute index `i`. -/
  hist : List α
  /-- Reader `a`'s cursor (independent progress). -/
  a : Cursor
  /-- Reader `b`'s cursor (independent progress). -/
  b : Cursor

/-- The read view of the abstract history.  Bounds use the same retention
    convention as `Log.base`; the lookup succeeds at every absolute index that
    exists in the full history. -/
def view (σ : SpecSys α cap) : ReadView α :=
  { total := σ.hist.length
    base := σ.hist.length - min σ.hist.length cap
    get? := fun p => σ.hist[p]? }

/-- The abstract view's bounds are ordered. -/
theorem view_base_le_total (σ : SpecSys α cap) :
    (view σ).base ≤ (view σ).total := by
  simp only [view]
  omega

/-- One transition of the abstract system, mirroring `Core.step` pointwise:
    an append extends the full history; a read runs the shared state machine
    on the abstract view; a cancel only sets the flag of the targeted cursor.
    The pair order is `(output, next system)`, exactly as in `Core.step`. -/
def specStep (σ : SpecSys α cap) : Action α → StepOut α × SpecSys α cap
  | .append x =>
    (.appended (σ.hist.length + 1), { σ with hist := σ.hist ++ [x] })
  | .readA =>
    let r := readView (view σ) σ.a
    (.readA r, { σ with a := r.cursor })
  | .readB =>
    let r := readView (view σ) σ.b
    (.readB r, { σ with b := r.cursor })
  | .cancelA =>
    let c := cancelCursor σ.a
    (.cancelA c, { σ with a := c })
  | .cancelB =>
    let c := cancelCursor σ.b
    (.cancelB c, { σ with b := c })

/-- Accumulator of an abstract script run, mirroring `Core.TraceAcc`. -/
structure SpecTraceAcc (α : Type) (cap : Nat) where
  sys : SpecSys α cap
  outs : List (StepOut α) := []
  deliveredA : List α := []
  deliveredB : List α := []

/-- Advance the abstract trace by one action, collecting delivered values. -/
def specAdvance (acc : SpecTraceAcc α cap) (act : Action α) :
    SpecTraceAcc α cap :=
  let p := specStep acc.sys act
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

/-- Run an arbitrary action script on the abstract system. -/
def specScript (σ0 : SpecSys α cap) (acts : List (Action α)) :
    SpecTraceAcc α cap :=
  acts.foldl (fun acc act => specAdvance acc act) { sys := σ0 }

/-- Per-reader delivery invariant relative to the cursor `c0` it started
    with:

    * the current position equals `c0.pos + delivered.length` — every delivery
      advanced by exactly one and nothing else moved the cursor;
    * the `i`-th delivered value is the history entry at absolute index
      `c0.pos + i` — deliveries are consecutive, in append order, with no gap
      and no duplicate. -/
def ReaderGood (hist : List α) (c0 c : Cursor) (del : List α) : Prop :=
  c.pos = c0.pos + del.length ∧
  ∀ i : Nat, i < del.length → del[i]? = hist[c0.pos + i]?

/-- The two-reader invariant for a whole trace, relative to the initial system. -/
def SpecGood (σ0 : SpecSys α cap) (acc : SpecTraceAcc α cap) : Prop :=
  ReaderGood acc.sys.hist σ0.a acc.sys.a acc.deliveredA ∧
  ReaderGood acc.sys.hist σ0.b acc.sys.b acc.deliveredB

/-- One action preserves the two-reader invariant.  This is the core
    arbitrary-interleaving argument: the proof does not constrain the order or
    number of actions, so it applies to every interleaving. -/
theorem specAdvance_preserves_good (σ0 : SpecSys α cap)
    (acc : SpecTraceAcc α cap) (hg : SpecGood σ0 acc) (act : Action α) :
    SpecGood σ0 (specAdvance acc act) := by
  unfold SpecGood ReaderGood at hg
  obtain ⟨⟨hpa, hma⟩, ⟨hpb, hmb⟩⟩ := hg
  cases act with
  | append x =>
    have hred : specAdvance acc (Action.append x) =
        { sys := { acc.sys with hist := acc.sys.hist ++ [x] }
          outs := acc.outs ++ [StepOut.appended (acc.sys.hist.length + 1)]
          deliveredA := acc.deliveredA
          deliveredB := acc.deliveredB } := by rfl
    rw [hred]
    unfold SpecGood ReaderGood
    constructor
    · constructor
      · exact hpa
      · intro i hi
        have heq := hma i hi
        have hsome : acc.deliveredA[i]? = some acc.deliveredA[i] :=
          List.getElem?_eq_getElem hi
        have hidx : σ0.a.pos + i < acc.sys.hist.length := by
          by_cases hlt : σ0.a.pos + i < acc.sys.hist.length
          · exact hlt
          · have hnone : acc.sys.hist[σ0.a.pos + i]? = none :=
              List.getElem?_eq_none (by omega)
            rw [hnone] at heq
            rw [hsome] at heq
            injection heq
        have happ : (acc.sys.hist ++ [x])[σ0.a.pos + i]? =
            acc.sys.hist[σ0.a.pos + i]? :=
          List.getElem?_append_left hidx
        exact heq.trans happ.symm
    · constructor
      · exact hpb
      · intro i hi
        have heq := hmb i hi
        have hsome : acc.deliveredB[i]? = some acc.deliveredB[i] :=
          List.getElem?_eq_getElem hi
        have hidx : σ0.b.pos + i < acc.sys.hist.length := by
          by_cases hlt : σ0.b.pos + i < acc.sys.hist.length
          · exact hlt
          · have hnone : acc.sys.hist[σ0.b.pos + i]? = none :=
              List.getElem?_eq_none (by omega)
            rw [hnone] at heq
            rw [hsome] at heq
            injection heq
        have happ : (acc.sys.hist ++ [x])[σ0.b.pos + i]? =
            acc.sys.hist[σ0.b.pos + i]? :=
          List.getElem?_append_left hidx
        exact heq.trans happ.symm
  | cancelA =>
    have hred : specAdvance acc Action.cancelA =
        { sys := { acc.sys with a := cancelCursor acc.sys.a }
          outs := acc.outs ++ [StepOut.cancelA (cancelCursor acc.sys.a)]
          deliveredA := acc.deliveredA
          deliveredB := acc.deliveredB } := by rfl
    rw [hred]
    unfold SpecGood ReaderGood
    constructor
    · constructor
      · have hcapos : (cancelCursor acc.sys.a).pos = acc.sys.a.pos := rfl
        exact hcapos.trans hpa
      · exact hma
    · exact ⟨hpb, hmb⟩
  | cancelB =>
    have hred : specAdvance acc Action.cancelB =
        { sys := { acc.sys with b := cancelCursor acc.sys.b }
          outs := acc.outs ++ [StepOut.cancelB (cancelCursor acc.sys.b)]
          deliveredA := acc.deliveredA
          deliveredB := acc.deliveredB } := by rfl
    rw [hred]
    unfold SpecGood ReaderGood
    constructor
    · exact ⟨hpa, hma⟩
    · constructor
      · have hcbpos : (cancelCursor acc.sys.b).pos = acc.sys.b.pos := rfl
        exact hcbpos.trans hpb
      · exact hmb
  | readA =>
    have hbt : (view acc.sys).base ≤ (view acc.sys).total :=
      view_base_le_total acc.sys
    unfold specAdvance
    simp only [specStep]
    unfold SpecGood ReaderGood
    constructor
    · cases hr : readView (view acc.sys) acc.sys.a with
      | delivered x c' =>
        simp only [ReadResult.cursor]
        have hinv := readView_delivered_inv (view acc.sys) acc.sys.a x c' hr
        obtain ⟨hcf, hc'eq, hbl, hlt, hget⟩ := hinv
        unfold view at hget
        constructor
        · have hpos1 : c'.pos = acc.sys.a.pos + 1 := by
            rw [hc'eq]
          rw [hpos1, hpa, List.length_append, List.length_singleton]
          omega
        · intro i hi
          by_cases hiD : i < acc.deliveredA.length
          · have happ : (acc.deliveredA ++ [x])[i]? = acc.deliveredA[i]? :=
              List.getElem?_append_left hiD
            rw [happ]
            exact hma i hiD
          · have hieq : i = acc.deliveredA.length := by
              simp only [List.length_append, List.length_singleton] at hi
              omega
            subst hieq
            have hlast : (acc.deliveredA ++ [x])[acc.deliveredA.length]? = some x := by
              rw [List.getElem?_append_right (Nat.le_refl _)]
              simp
            rw [hlast]
            have hposEq : acc.sys.a.pos = σ0.a.pos + acc.deliveredA.length := hpa
            rw [← hposEq]
            exact hget.symm
      | cancelled c0 =>
        simp only [ReadResult.cursor]
        have hpos : c0.pos = acc.sys.a.pos :=
          readView_nonDelivered_pos (view acc.sys) acc.sys.a hbt
            (.cancelled c0) hr (by intro x c' h; injection h)
        exact ⟨by rw [hpos, hpa], hma⟩
      | noData c0 =>
        simp only [ReadResult.cursor]
        have hpos : c0.pos = acc.sys.a.pos :=
          readView_nonDelivered_pos (view acc.sys) acc.sys.a hbt
            (.noData c0) hr (by intro x c' h; injection h)
        exact ⟨by rw [hpos, hpa], hma⟩
      | evicted c0 =>
        simp only [ReadResult.cursor]
        have hpos : c0.pos = acc.sys.a.pos :=
          readView_nonDelivered_pos (view acc.sys) acc.sys.a hbt
            (.evicted c0) hr (by intro x c' h; injection h)
        exact ⟨by rw [hpos, hpa], hma⟩
      | ahead c0 =>
        simp only [ReadResult.cursor]
        have hpos : c0.pos = acc.sys.a.pos :=
          readView_nonDelivered_pos (view acc.sys) acc.sys.a hbt
            (.ahead c0) hr (by intro x c' h; injection h)
        exact ⟨by rw [hpos, hpa], hma⟩
    · exact ⟨hpb, hmb⟩
  | readB =>
    have hbt : (view acc.sys).base ≤ (view acc.sys).total :=
      view_base_le_total acc.sys
    unfold specAdvance
    simp only [specStep]
    unfold SpecGood ReaderGood
    constructor
    · exact ⟨hpa, hma⟩
    · cases hr : readView (view acc.sys) acc.sys.b with
      | delivered x c' =>
        simp only [ReadResult.cursor]
        have hinv := readView_delivered_inv (view acc.sys) acc.sys.b x c' hr
        obtain ⟨hcf, hc'eq, hbl, hlt, hget⟩ := hinv
        unfold view at hget
        constructor
        · have hpos1 : c'.pos = acc.sys.b.pos + 1 := by
            rw [hc'eq]
          rw [hpos1, hpb, List.length_append, List.length_singleton]
          omega
        · intro i hi
          by_cases hiD : i < acc.deliveredB.length
          · have happ : (acc.deliveredB ++ [x])[i]? = acc.deliveredB[i]? :=
              List.getElem?_append_left hiD
            rw [happ]
            exact hmb i hiD
          · have hieq : i = acc.deliveredB.length := by
              simp only [List.length_append, List.length_singleton] at hi
              omega
            subst hieq
            have hlast : (acc.deliveredB ++ [x])[acc.deliveredB.length]? = some x := by
              rw [List.getElem?_append_right (Nat.le_refl _)]
              simp
            rw [hlast]
            have hposEq : acc.sys.b.pos = σ0.b.pos + acc.deliveredB.length := hpb
            rw [← hposEq]
            exact hget.symm
      | cancelled c0 =>
        simp only [ReadResult.cursor]
        have hpos : c0.pos = acc.sys.b.pos :=
          readView_nonDelivered_pos (view acc.sys) acc.sys.b hbt
            (.cancelled c0) hr (by intro x c' h; injection h)
        exact ⟨by rw [hpos, hpb], hmb⟩
      | noData c0 =>
        simp only [ReadResult.cursor]
        have hpos : c0.pos = acc.sys.b.pos :=
          readView_nonDelivered_pos (view acc.sys) acc.sys.b hbt
            (.noData c0) hr (by intro x c' h; injection h)
        exact ⟨by rw [hpos, hpb], hmb⟩
      | evicted c0 =>
        simp only [ReadResult.cursor]
        have hpos : c0.pos = acc.sys.b.pos :=
          readView_nonDelivered_pos (view acc.sys) acc.sys.b hbt
            (.evicted c0) hr (by intro x c' h; injection h)
        exact ⟨by rw [hpos, hpb], hmb⟩
      | ahead c0 =>
        simp only [ReadResult.cursor]
        have hpos : c0.pos = acc.sys.b.pos :=
          readView_nonDelivered_pos (view acc.sys) acc.sys.b hbt
            (.ahead c0) hr (by intro x c' h; injection h)
        exact ⟨by rw [hpos, hpb], hmb⟩

/-- The invariant holds for the result of running **any** action script from
    any initial abstract system.  Quantifying over arbitrary `acts` is the
    formal statement of "any interleaving". -/
theorem specScript_good (σ0 : SpecSys α cap) (acts : List (Action α)) :
    SpecGood σ0 (specScript σ0 acts) := by
  have hfold : ∀ (acts : List (Action α)) (acc : SpecTraceAcc α cap),
      SpecGood σ0 acc →
      SpecGood σ0 (acts.foldl (fun acc act => specAdvance acc act) acc) := by
    intro acts
    induction acts with
    | nil => intro acc hg; exact hg
    | cons act rest ih =>
      intro acc hg
      simp only [List.foldl_cons]
      exact ih (specAdvance acc act) (specAdvance_preserves_good σ0 acc hg act)
  unfold specScript
  exact hfold acts
    ({ sys := σ0, outs := [], deliveredA := [], deliveredB := [] } :
      SpecTraceAcc α cap)
    (by
      unfold SpecGood ReaderGood
      constructor
      · constructor
        · rfl
        · intro i hi
          simp only [List.length_nil] at hi
          omega
      · constructor
        · rfl
        · intro i hi
          simp only [List.length_nil] at hi
          omega)

/-- The order/isolation guarantee in its direct unfolded form: after any
    interleaving, each cursor position is its initial position plus its own
    number of deliveries, and the deliveries are the consecutive history
    entries at `initialPos, initialPos+1, ...`. -/
theorem specScript_order (σ0 : SpecSys α cap) (acts : List (Action α)) :
    (specScript σ0 acts).sys.a.pos =
        σ0.a.pos + (specScript σ0 acts).deliveredA.length ∧
    (∀ i, i < (specScript σ0 acts).deliveredA.length →
      (specScript σ0 acts).deliveredA[i]? =
        (specScript σ0 acts).sys.hist[σ0.a.pos + i]?) ∧
    (specScript σ0 acts).sys.b.pos =
        σ0.b.pos + (specScript σ0 acts).deliveredB.length ∧
    (∀ i, i < (specScript σ0 acts).deliveredB.length →
      (specScript σ0 acts).deliveredB[i]? =
        (specScript σ0 acts).sys.hist[σ0.b.pos + i]?) := by
  have h := specScript_good σ0 acts
  unfold SpecGood ReaderGood at h
  obtain ⟨⟨hpa, hma⟩, ⟨hpb, hmb⟩⟩ := h
  exact ⟨hpa, hma, hpb, hmb⟩

end CursorDelivery.Spec
