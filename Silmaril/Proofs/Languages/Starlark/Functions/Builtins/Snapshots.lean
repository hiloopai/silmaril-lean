module

public import Silmaril.Languages.Starlark.Functions.Builtins.Operational.Defs

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.Builtins

open Silmaril.Languages.Starlark.Functions.Builtins
open Silmaril.Languages.Starlark.Lists

private def packPair (row : Entry) : Meaning Value :=
  allocateTuple [row.key, row.value]

private theorem pairs_eq {state final : State} {rows : List Entry} {pairs : List Value}
    (ran : SnapshotPairs state rows pairs final) :
    (rows.mapM packPair) state = .ok pairs final := by
  induction ran with
  | empty => rfl
  | pair allocated _ ih =>
    simp only [List.mapM_cons, bind, EStateM.bind, packPair, allocated]
    simp only [ih, pure, EStateM.pure]

private theorem pairs_total (rows : List Entry) (state : State) :
    ∃ pairs final, SnapshotPairs state rows pairs final := by
  induction rows generalizing state with
  | nil => exact ⟨[], state, .empty state⟩
  | cons row rows ih =>
    have allocated : ∃ next, packPair row state = .ok (.tuple state.heap.size) next := ⟨_, rfl⟩
    obtain ⟨next, packed⟩ := allocated
    obtain ⟨pairs, final, ran⟩ := ih next
    exact ⟨_, _, .pair packed ran⟩

private theorem fields_eq {state final : State} {rows : List Entry} {kind : DictSnapshot} {values : List Value}
    (ran : SnapshotFields state rows kind values final) :
    snapshotFields kind rows state = .ok values final := by
  cases ran with
  | keys | values => rfl
  | items pairs => exact pairs_eq pairs

private theorem fields_total (state : State) (rows : List Entry) (kind : DictSnapshot) :
    ∃ values final, SnapshotFields state rows kind values final := by
  cases kind with
  | keys => exact ⟨_, _, .keys⟩
  | values => exact ⟨_, _, .values⟩
  | items =>
    obtain ⟨pairs, final, ran⟩ := pairs_total rows state
    exact ⟨pairs, final, .items ran⟩

theorem snapshots_iff_snapshotAt (state : State) (address : Address) (kind : DictSnapshot)
    (out : Outcome Value) : Snapshots state address kind out ↔ snapshotAt kind address state = out := by
  constructor
  · intro ran
    cases ran with
    | readError read => simp [snapshotAt, read]
    | read read fields => simp [snapshotAt, read, fields_eq fields, bind, EStateM.bind]
  · intro equal
    rw [← equal, snapshotAt]
    cases read : Comparison.dictionaryEntries state.heap address with
    | error => exact .readError read
    | ok rows =>
      obtain ⟨fields, next, allocated⟩ := fields_total state rows kind
      change Snapshots state address kind ((snapshotFields kind rows >>= allocate) state)
      simp only [bind, EStateM.bind, fields_eq allocated]
      exact .read read allocated

private theorem pairCells_keep {base : Address} {rows : List Entry} {before after : Heap}
    (found : snapshotPairCells before base rows)
    (keeps : ∀ index, base ≤ index → index < base + rows.length → after[index]? = before[index]?) :
    snapshotPairCells after base rows := by
  induction rows generalizing base with
  | nil => trivial
  | cons row rows ih =>
    obtain ⟨first, rest⟩ := found
    have read := keeps base (Nat.le_refl _) (by simp)
    refine ⟨by simpa only [Heap.tupleFields, read] using first, ?_⟩
    apply ih rest
    intro index below within
    exact keeps index (Nat.le_trans (Nat.le_succ base) below)
      (by simpa only [List.length_cons, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using within)

private theorem pairs_layout {state final : State} {rows : List Entry} {pairs : List Value}
    (ran : SnapshotPairs state rows pairs final) :
    pairs = snapshotPairRefs state.heap.size rows ∧ final.heap.size = state.heap.size + rows.length ∧
      (∀ index, index < state.heap.size → final.heap[index]? = state.heap[index]?) ∧
      snapshotPairCells final.heap state.heap.size rows := by
  induction ran with
  | empty => simp [snapshotPairRefs, snapshotPairCells]
  | @pair state next final row rows pairs allocated _ ih =>
    have cell : ∃ code, next = { state with heap := state.heap.push ⟨.tuple [row.key, row.value] code, false⟩ } := by
      unfold allocateTuple at allocated
      injection allocated with _ result
      exact ⟨_, result.symm⟩
    obtain ⟨code, rfl⟩ := cell
    obtain ⟨rfl, size, keeps, rest⟩ := ih
    refine ⟨by simp [snapshotPairRefs], by simp at size ⊢; omega, ?_, ?_⟩
    · intro index below
      rw [keeps index (by simp; omega)]
      simp [Array.getElem?_push, Nat.ne_of_lt below]
    · change final.heap.tupleFields state.heap.size = .ok [row.key, row.value] ∧ _
      have first := keeps state.heap.size (by simp)
      exact ⟨by simp [Heap.tupleFields, first], by simpa using rest⟩

private theorem layout_of_fields {state next : State} {kind : DictSnapshot} {rows : List Entry}
    {fields : List Value} (ran : SnapshotFields state rows kind fields next) :
    next.heap.size = snapshotListAddress kind state.heap.size rows ∧
    (∀ index, index < state.heap.size → next.heap[index]? = state.heap[index]?) ∧
    SnapshotLayout kind state.heap.size rows (next.heap.push ⟨.list fields, false⟩) := by
  cases ran with
  | keys =>
    refine ⟨by simp [snapshotListAddress], fun _ _ => rfl, ⟨?_, by intro h; cases h⟩⟩
    simp [snapshotListAddress, snapshotListFields]
  | values =>
    refine ⟨by simp [snapshotListAddress], fun _ _ => rfl, ⟨?_, by intro h; cases h⟩⟩
    simp [snapshotListAddress, snapshotListFields]
  | items pairs =>
    obtain ⟨rfl, size, preserves, cells⟩ := pairs_layout pairs
    refine ⟨by simpa [snapshotListAddress] using size, preserves, ⟨?_, ?_⟩⟩
    · simp [snapshotListAddress, snapshotListFields, ← size]
    · intro _
      apply pairCells_keep cells
      intro index _ below
      rw [← size] at below
      simp [Array.getElem?_push, Nat.ne_of_lt below]

theorem snapshots_layout {state final : State} {address : Address} {kind : DictSnapshot}
    {rows : List Entry} {value : Value}
    (read : Comparison.dictionaryEntries state.heap address = .ok rows)
    (ran : Snapshots state address kind (.ok value final)) :
    value = .list (snapshotListAddress kind state.heap.size rows) ∧
      final.heap.size = snapshotListAddress kind state.heap.size rows + 1 ∧
      (∀ index, index < state.heap.size → final.heap[index]? = state.heap[index]?) ∧
      SnapshotLayout kind state.heap.size rows final.heap := by
  cases ran with
  | read reached fields =>
    rw [read] at reached
    cases reached
    obtain ⟨address, keeps, layout⟩ := layout_of_fields fields
    refine ⟨congrArg Value.list address, by simp [address], ?_, layout⟩
    intro index below
    have bound : index < (snapshotListAddress kind state.heap.size rows) := by
      unfold snapshotListAddress
      omega
    rw [← address] at bound
    simp [Array.getElem?_push, Nat.ne_of_lt bound, keeps index below]

theorem snapshotLayout_after_edit {kind : DictSnapshot} {base : Address} {rows : List Entry}
    {state final : State} {receiver : Address} {edit : Contents → Except Error Contents}
    (layout : SnapshotLayout kind base rows state.heap) (older : receiver < base)
    (ran : editCell receiver edit state = .ok () final) :
    SnapshotLayout kind base rows final.heap := by
  have keeps (index : Address) (later : base ≤ index) : final.heap[index]? = state.heap[index]? := by
    cases found : state.heap[receiver]? with
    | none => simp [editCell, getCell, found, bind, EStateM.bind] at ran
    | some cell =>
      simp only [editCell, getCell, found, bind, EStateM.bind] at ran
      split at ran
      · contradiction
      · split at ran
        · contradiction
        · split at ran
          · contradiction
          · split at ran
            · cases ran
              exact Array.getElem?_setIfInBounds_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le older later))
            · contradiction
  refine ⟨?_, fun item => pairCells_keep (layout.pairs item) fun index later _ => keeps index later⟩
  exact (keeps (snapshotListAddress kind base rows) (Nat.le_add_right _ _)).trans layout.outer

end Silmaril.Proofs.Languages.Starlark.Functions.Builtins
