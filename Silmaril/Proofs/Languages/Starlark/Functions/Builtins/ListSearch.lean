module

public import Silmaril.Languages.Starlark.Functions.Builtins.ListSearch.Operational.Defs
import Silmaril.Languages.Starlark.Lists.Thms
import Silmaril.Languages.Starlark.Lists.Comparison.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.Builtins

open Silmaril.Languages.Starlark.Functions.Builtins
open Silmaril.Languages.Starlark.Lists

private theorem search_eq {heap : Heap} {needle : Value} {position : Nat} {fields : List Value}
    {out : Except Error (Option Nat)} (ran : ListSearches heap needle position fields out) :
    listSearch heap needle position fields = out := by
  induction ran with
  | missing => rfl
  | matched checked | failed checked =>
    simp [listSearch, (Comparison.equalAt_iff ..).mp checked]
  | skipped checked _ ih => simp [listSearch, (Comparison.equalAt_iff ..).mp checked, ih]

private theorem search_run (heap : Heap) (needle : Value) (position : Nat) (fields : List Value) :
    ListSearches heap needle position fields (listSearch heap needle position fields) := by
  induction fields generalizing position with
  | nil => exact .missing _
  | cons field rest ih =>
    simp only [listSearch]
    cases observed : Comparison.equalAt heap Comparison.defaultDepth field needle with
    | error => exact .failed ((Comparison.equalAt_iff ..).mpr observed)
    | ok result =>
      cases result with
      | true => exact .matched ((Comparison.equalAt_iff ..).mpr observed)
      | false => exact .skipped ((Comparison.equalAt_iff ..).mpr observed) (ih _)

theorem listSearches_iff_listSearch (heap : Heap) (needle : Value) (position : Nat) (fields : List Value)
    (out : Except Error (Option Nat)) :
    ListSearches heap needle position fields out ↔ listSearch heap needle position fields = out :=
  ⟨search_eq, fun equal => equal ▸ search_run heap needle position fields⟩

private theorem removalFields_iff (heap : Heap) (address : Address) (needle : Value)
    (fields : List Value) (out : Except Error (List Value)) :
    ListRemovalFields heap address needle fields out ↔ removeListFields heap address needle fields = out := by
  constructor
  · intro ran
    cases ran with
    | failed ran | missing ran | removed ran =>
      simp [removeListFields, bind, Except.bind, search_eq ran, List.eraseIdx_eq_take_drop_succ] <;> rfl
  · intro equal
    rw [← equal]
    have searched := search_run heap needle 0 fields
    simp only [removeListFields, bind, Except.bind]
    cases found : listSearch heap needle 0 fields with
    | error => exact .failed (found ▸ searched)
    | ok result =>
      cases result with
      | none => exact .missing (found ▸ searched)
      | some position =>
        simpa only [pure, Except.pure, List.eraseIdx_eq_take_drop_succ] using
          (ListRemovalFields.removed (address := address) (found ▸ searched))

theorem listRemoves_iff_removeListAt (state : State) (address : Address) (needle : Value) (out : Outcome Value) :
    ListRemoves state address needle out ↔ removeListAt address needle state = out := by
  have edit := listEdits_iff_editList state address (removalFields_iff state.heap address needle)
  constructor
  · intro ran
    cases ran with
    | edit ran =>
      simp only [removeListAt, bind, EStateM.bind, (edit _).mp ran]
      rename_i result
      cases result <;> rfl
  · intro equal
    rw [← equal]
    have ran := ListRemoves.edit ((edit _).mpr rfl)
    simp only [removeListAt, bind, EStateM.bind]
    cases reached : editList address (removeListFields state.heap address needle) state <;>
      rw [reached] at ran <;> exact ran

private theorem bound_eq {start : Bool} {length : Nat} {value : Option Value} {out : Except Error Nat}
    (ran : ListIndexBounds start length value out) : listIndexBound start length value = out :=
  (windowBounds_iff_checkedWindowBound ..).mp ran

private theorem bound_run (start : Bool) (length : Nat) (value : Option Value) :
    ListIndexBounds start length value (listIndexBound start length value) :=
  (windowBounds_iff_checkedWindowBound ..).mpr rfl

private theorem query_eq {heap : Heap} {address : Address} {needle : Value} {start stop : Option Value}
    {out : Except Error Value} (ran : ListIndexQueries heap address needle start stop out) :
    listIndexQuery heap address needle start stop = out := by
  cases ran with
  | readError read => simp [listIndexQuery, bind, Except.bind, read]
  | startError read start => simp [listIndexQuery, bind, Except.bind, read, bound_eq start]
  | endError read start stop => simp [listIndexQuery, bind, Except.bind, read, bound_eq start, bound_eq stop]
  | searched read start stop ran =>
    simp only [listIndexQuery, bind, Except.bind, read, bound_eq start, bound_eq stop, search_eq ran]
    rename_i found
    cases found with
    | error => rfl
    | ok result => cases result <;> rfl

private theorem query_run (heap : Heap) (address : Address) (needle : Value) (start stop : Option Value) :
    ListIndexQueries heap address needle start stop (listIndexQuery heap address needle start stop) := by
  have exactQuery (result : Except Error Value) (ran : ListIndexQueries heap address needle start stop result) :=
    query_eq ran ▸ ran
  cases read : Comparison.SequenceKind.list.elements heap address with
  | error => exact exactQuery _ (.readError read)
  | ok fields =>
    have first := bound_run true fields.length start
    cases startAt : listIndexBound true fields.length start with
    | error => exact exactQuery _ (.startError read (startAt ▸ first))
    | ok firstIndex =>
      have last := bound_run false fields.length stop
      cases stopAt : listIndexBound false fields.length stop with
      | error => exact exactQuery _ (.endError read (startAt ▸ first) (stopAt ▸ last))
      | ok lastIndex =>
        exact exactQuery _ (.searched read (startAt ▸ first) (stopAt ▸ last) (search_run heap needle firstIndex _))

theorem listIndexes_iff_indexListAt (state : State) (address : Address) (needle : Value)
    (start stop : Option Value) (out : Outcome Value) :
    ListIndexes state address needle start stop out ↔ indexListAt address needle start stop state = out := by
  constructor
  · intro ran
    cases ran with
    | read ran => rw [indexListAt, query_eq ran]
  · intro equal
    rw [← equal]
    exact .read (query_run state.heap address needle start stop)

end Silmaril.Proofs.Languages.Starlark.Functions.Builtins
