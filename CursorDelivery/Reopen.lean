import CursorDelivery.Core

/-!
# CursorDelivery.Reopen

Persistence and reopen verification for cursors.

A `Snapshot α` is the small, serializable state needed to resume a reader
after a restart: the retention capacity, the total append counter, the retained
window contents (newest first, exactly `min total cap` events for a
well-formed snapshot), and both readers' cursor positions and cancellation
flags.

The formal results are:

* `snapshotOf_wf` — a snapshot taken from a live `System` is well-formed;
* `restore` / `restore?` — rebuild an executable `System` from a snapshot,
  reconstructing the `Window.size_le` and `Log.window_size` proofs;
* `reopen_withinRetention_iff` — after reopen, the executable
  `Cursor.withinRetention` verdict is true exactly when the saved position
  lies in the retained interval
  `[total - min total cap, total]` (for the delivered configuration `cap = 256`,
  this is the newest 256 events);
* `restore_read_eq_snapshot_view` — a read on a restored cursor is the same
  state-machine outcome as a read on the view built directly from the saved
  entries;
* `restore?_snapshotOf` / `restore_snapshotOf_fields` — taking a snapshot of
  a running system and restoring it recovers the total, the window list and
  both cursors.

The Nat-specific text codec `encodeNatSnapshot` / `decodeNatSnapshot` is used
by the executable `Main` for a real file round-trip check.
-/

namespace CursorDelivery.Reopen

/-- Persisted reopen state.  `entries` is the retained window, oldest first. -/
structure Snapshot (α : Type) where
  /-- Retention capacity (256 in the delivered configuration). -/
  cap : Nat
  /-- Total events ever appended at snapshot time. -/
  total : Nat
  /-- The retained entries, oldest first; length `= min total cap` when WF. -/
  entries : List α
  /-- Reader `a`'s saved next-index. -/
  aPos : Nat := 0
  /-- Reader `a`'s saved cancellation flag. -/
  aCancelled : Bool := false
  /-- Reader `b`'s saved next-index. -/
  bPos : Nat := 0
  /-- Reader `b`'s saved cancellation flag. -/
  bCancelled : Bool := false
  deriving Repr

/-- Well-formedness: the snapshot stores exactly the newest `min total cap`
    events, matching `Log.window_size` for a live system. -/
def Snapshot.WF (snap : Snapshot α) : Prop :=
  snap.entries.length = min snap.total snap.cap

/-- Executable Boolean check of `Snapshot.WF` (used by the decoder). -/
def Snapshot.wfCheck (snap : Snapshot α) : Bool :=
  snap.entries.length == min snap.total snap.cap

/-- The retention floor recorded by a snapshot:
    `base = total - min total cap`. -/
def Snapshot.base (snap : Snapshot α) : Nat :=
  snap.total - min snap.total snap.cap

/-- Extract a persistence snapshot from a running two-reader system. -/
def snapshotOf (s : System α cap) : Snapshot α :=
  { cap := cap
    total := s.log.total
    entries := s.log.window.toList
    aPos := s.a.pos
    aCancelled := s.a.cancelled
    bPos := s.b.pos
    bCancelled := s.b.cancelled }

/-- A snapshot taken from a live system is well-formed: the window list length
    is the array size, which `Log.window_size` fixes to `min total cap`. -/
theorem snapshotOf_wf (s : System α cap) : (snapshotOf s).WF := by
  simp only [Snapshot.WF, snapshotOf, Window.toList, Array.length_toList,
    s.log.window_size]

/-- Reconstruct the executable system from a well-formed snapshot.  The array
    is rebuilt from the saved list and the capacity/size proofs are supplied
    from `hwf`. -/
def restore (snap : Snapshot α) (_hcap : 0 < snap.cap) (hwf : snap.WF) :
    System α snap.cap :=
  let arr : Array α := snap.entries.toArray
  have hlen : arr.size = snap.entries.length := List.size_toArray
  have hle : arr.size ≤ snap.cap := by
    rw [hlen, hwf]
    exact Nat.min_le_right snap.total snap.cap
  let w : Window α snap.cap := { values := arr, size_le := hle }
  let l : Log α snap.cap :=
    { window := w
      total := snap.total
      window_size := by rw [hlen, hwf] }
  { log := l
    a := { pos := snap.aPos, cancelled := snap.aCancelled }
    b := { pos := snap.bPos, cancelled := snap.bCancelled } }

/-- Total restore for decoded/untrusted snapshots: succeeds only when the
    capacity is positive and the well-formedness check passes. -/
def restore? (snap : Snapshot α) : Option (System α snap.cap) :=
  if hc : 0 < snap.cap then
    if hwf : snap.wfCheck = true then
      have hw : snap.WF := by
        simp only [Snapshot.WF, Snapshot.wfCheck, beq_iff_eq] at hwf
        exact hwf
      some (restore snap hc hw)
    else none
  else none

/-- The restored log keeps the snapshot's total counter. -/
theorem restore_total (snap : Snapshot α) (hc : 0 < snap.cap) (hw : snap.WF) :
    (restore snap hc hw).log.total = snap.total := rfl

/-- The restored window array is exactly the saved entry list's array. -/
theorem restore_window_values (snap : Snapshot α) (hc : 0 < snap.cap)
    (hw : snap.WF) :
    (restore snap hc hw).log.window.values = snap.entries.toArray := rfl

/-- The restored log's retention floor equals the snapshot floor. -/
theorem restore_base (snap : Snapshot α) (hc : 0 < snap.cap) (hw : snap.WF) :
    (restore snap hc hw).log.base = snap.base := by
  have h1 : (restore snap hc hw).log.base =
      snap.total - (restore snap hc hw).log.window.values.size := rfl
  rw [h1, restore_window_values]
  have hlen : snap.entries.toArray.size = snap.entries.length :=
    List.size_toArray
  rw [hlen, hw]
  rfl

/-- **Reopen verification theorem.**  After restoring a snapshot, the
    executable retention check `Cursor.withinRetention` for a cursor at
    `cpos` is `true` exactly when `cpos` is inside the saved retained
    interval `[snap.base, snap.total]` — the newest `cap` events
    (`cap = 256` for the delivered executable). -/
theorem reopen_withinRetention_iff (snap : Snapshot α) (hc : 0 < snap.cap)
    (hw : snap.WF) (cpos : Nat) (cc : Bool) :
    Cursor.withinRetention (restore snap hc hw).log
        { pos := cpos, cancelled := cc } = true ↔
      snap.base ≤ cpos ∧ cpos ≤ snap.total := by
  rw [Cursor.withinRetention_iff]
  rw [restore_base snap hc hw, restore_total snap hc hw]

/-- The read view defined directly from a snapshot's saved entries. -/
def Snapshot.view (snap : Snapshot α) : ReadView α :=
  { total := snap.total
    base := snap.base
    get? := fun p => snap.entries[p - snap.base]? }

/-- Lookup in the restored log agrees with indexing the saved entry list at
    the same absolute offset. -/
theorem restore_eventAt?_eq (snap : Snapshot α) (hc : 0 < snap.cap)
    (hw : snap.WF) (p : Nat) :
    (restore snap hc hw).log.eventAt? p = snap.entries[p - snap.base]? := by
  unfold Log.eventAt?
  rw [restore_base snap hc hw, restore_window_values]
  rw [← Array.getElem?_toList]

/-- **Reopen read agreement.**  A read on a cursor of a restored system has
    exactly the same outcome as running the shared `readView` machine on the
    view built from the snapshot entries; hence reopening preserves both the
    verdict and the delivered sequence semantics. -/
theorem restore_read_eq_snapshot_view (snap : Snapshot α) (hc : 0 < snap.cap)
    (hw : snap.WF) (c : Cursor) :
    (restore snap hc hw).log.read c = readView snap.view c := by
  apply readView_congr
  · exact restore_total snap hc hw
  · exact restore_base snap hc hw
  · intro p _hp _hpt
    simp only [Snapshot.view]
    exact restore_eventAt?_eq snap hc hw p

/-- Restoring a snapshot taken from a live system succeeds. -/
theorem restore?_snapshotOf (s : System α cap) (hcap : 0 < cap) :
    restore? (snapshotOf s) =
      some (restore (snapshotOf s) hcap (snapshotOf_wf s)) := by
  have hwf : (snapshotOf s).entries.length =
      min (snapshotOf s).total (snapshotOf s).cap := snapshotOf_wf s
  have hcheck : (snapshotOf s).wfCheck = true := by
    simp only [Snapshot.wfCheck]
    rw [hwf]
    simp
  have hcap' : 0 < (snapshotOf s).cap := hcap
  unfold restore?
  rw [dif_pos hcap', dif_pos hcheck]

/-- The observable state recovered by the round trip: total counter, window
    list and both cursors are identical to the original system. -/
theorem restore_snapshotOf_fields (s : System α cap) (hcap : 0 < cap) :
    let sys := restore (snapshotOf s) hcap (snapshotOf_wf s)
    sys.log.total = s.log.total ∧
    sys.log.window.toList = s.log.window.toList ∧
    sys.a = s.a ∧ sys.b = s.b := by
  refine' ⟨rfl, _, rfl, rfl⟩
  simp only [restore, snapshotOf, Window.toList, List.toList_toArray]

/-! ### Nat text codec (used by the executable reopen check) -/

/-- Magic first line of the snapshot file format. -/
def snapshotMagic : String := "cursor-delivery-snapshot/1"

/-- Encode a Nat-event snapshot as a human-readable line-oriented text
    format with `key=value` header lines and a comma-separated entry list. -/
def encodeNatSnapshot (snap : Snapshot Nat) : String :=
  String.intercalate "\n"
    [ snapshotMagic
    , s!"cap={snap.cap}"
    , s!"total={snap.total}"
    , s!"aPos={snap.aPos}"
    , s!"aCancelled={if snap.aCancelled then "1" else "0"}"
    , s!"bPos={snap.bPos}"
    , s!"bCancelled={if snap.bCancelled then "1" else "0"}"
    , "entries=" ++ String.intercalate "," (snap.entries.map toString) ]

/-- Parse one `key=value` line; lines without exactly one `=` are ignored. -/
private def parseKV? (line : String) : Option (String × String) :=
  match line.splitOn "=" with
  | [k, v] => some (k, v)
  | _ => none

/-- Parse the comma-separated Nat entry list; an empty field means `[]`. -/
private def parseNatEntryList (s : String) : Option (List Nat) :=
  if s.isEmpty then some []
  else List.mapM String.toNat? (s.splitOn ",")

/-- Decode the seven `key=value` header fields of a snapshot.  Every field
    must be present and numeric where expected; otherwise `none`. -/
private def decodeSnapshotKV (kv : List (String × String)) :
    Option (Snapshot Nat) := do
  let capS ← kv.lookup "cap"
  let totalS ← kv.lookup "total"
  let aPosS ← kv.lookup "aPos"
  let aCancS ← kv.lookup "aCancelled"
  let bPosS ← kv.lookup "bPos"
  let bCancS ← kv.lookup "bCancelled"
  let entryS ← kv.lookup "entries"
  let cap ← capS.toNat?
  let total ← totalS.toNat?
  let aPos ← aPosS.toNat?
  let aCancN ← aCancS.toNat?
  let bPos ← bPosS.toNat?
  let bCancN ← bCancS.toNat?
  let entries ← parseNatEntryList entryS
  pure ({ cap := cap, total := total, entries := entries
          aPos := aPos, aCancelled := aCancN == 1
          bPos := bPos, bCancelled := bCancN == 1 } : Snapshot Nat)

/-- Decode a snapshot text produced by `encodeNatSnapshot`; returns `none`
    on any malformed header or non-numeric field. -/
def decodeNatSnapshot (text : String) : Option (Snapshot Nat) :=
  match text.splitOn "\n" with
  | [] => none
  | magic :: rest =>
    if magic != snapshotMagic then none
    else decodeSnapshotKV (rest.filterMap parseKV?)

end CursorDelivery.Reopen
