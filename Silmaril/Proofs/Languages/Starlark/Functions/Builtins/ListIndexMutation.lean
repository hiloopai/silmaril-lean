module

public import Silmaril.Languages.Starlark.Functions.Builtins.Operational.Defs
import Silmaril.Languages.Starlark.Lists.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.Builtins

open Silmaril.Languages.Starlark.Functions.Builtins
open Silmaril.Languages.Starlark.Lists

private theorem conversion_eq {overflow : Int → Error} {value : Value} {out : Except Error Int}
    (ran : ListMethodIndices overflow value out) : listMethodIndex overflow value = out := by
  cases ran with
  | notInt excluded =>
    cases value with
    | scalar value => cases value <;> first | exact (excluded _ rfl).elim | rfl
    | _ => rfl
  | overflow invalid => simp [listMethodIndex, checkedNativeMethodInt, invalid]
  | explicit valid => simp [listMethodIndex, checkedNativeMethodInt, valid]

private theorem conversion_run (overflow : Int → Error) (value : Value) :
    ListMethodIndices overflow value (listMethodIndex overflow value) := by
  cases value with
  | scalar value =>
    cases value with
    | int n =>
      by_cases fits : -9223372036854775808 ≤ n ∧ n ≤ 9223372036854775807
      · simpa only [listMethodIndex, checkedNativeMethodInt, ite_eq_left fits] using (ListMethodIndices.explicit (overflow := overflow) fits)
      · simpa only [listMethodIndex, checkedNativeMethodInt, ite_eq_right fits] using (ListMethodIndices.overflow (overflow := overflow) fits)
    | _ => exact .notInt (by intro _ same; cases same)
  | _ => exact .notInt (by intro _ same; cases same)

private theorem index_eq {length : Nat} {index : Option Value} {out : Except Error (Fin length)}
    (ran : ListPopIndices length index out) : listPopIndex length index = out := by
  cases ran with
  | last => rfl
  | supplied converted => simp only [listPopIndex, conversion_eq converted]; rfl

private theorem index_run (length : Nat) (index : Option Value) :
    ListPopIndices length index (listPopIndex length index) := by
  cases index with
  | none => exact .last
  | some value => exact .supplied (conversion_run _ value)

private theorem pop_eq {state : State} {address : Address} {index : Option Value} {out : Outcome Value}
    (ran : ListPops state address index out) : popListAt address index state = out := by
  cases ran with
  | dangling read =>
    simp [popListAt, listElements, projectCell, getCell, read, bind, EStateM.bind]
  | @wrongKind cell read notList =>
    obtain ⟨contents, frozen⟩ := cell
    cases contents <;> first
    | exact (notList _ rfl).elim
    | simp [popListAt, listElements, projectCell, getCell, read, bind, EStateM.bind, throw] <;> rfl
  | badIndex read resolved =>
    simp [popListAt, listElements, projectCell, getCell, read, index_eq resolved, fromExcept,
      bind, EStateM.bind, pure, EStateM.pure] <;> rfl
  | frozen read resolved =>
    simp [popListAt, listElements, projectCell, getCell, read, index_eq resolved, fromExcept, editList,
      editCell, bind, EStateM.bind, pure, EStateM.pure]
  | active read resolved active =>
    simp [popListAt, listElements, projectCell, getCell, read, index_eq resolved, fromExcept, editList,
      editCell, active, bind, EStateM.bind, pure, EStateM.pure]
  | removed read resolved idle =>
    simp [popListAt, listElements, projectCell, getCell, read, index_eq resolved, fromExcept, editList,
      editCell, idle, bind, EStateM.bind, pure, EStateM.pure, Contents.sameMutableKind,
      List.eraseIdx_eq_take_drop_succ] <;> rfl

theorem listPops_iff_popListAt (state : State) (address : Address) (index : Option Value) (out : Outcome Value) :
    ListPops state address index out ↔ popListAt address index state = out := by
  refine ⟨pop_eq, fun equal => ?_⟩
  rw [← equal]
  have exactPop (result : Outcome Value) (ran : ListPops state address index result) := pop_eq ran ▸ ran
  cases read : state.heap[address]? with
  | none => exact exactPop _ (.dangling read)
  | some cell =>
    obtain ⟨contents, frozen⟩ := cell
    cases contents with
    | list fields =>
      have resolution := index_run fields.length index
      cases resolved : listPopIndex fields.length index with
      | error => exact exactPop _ (.badIndex read (resolved ▸ resolution))
      | ok =>
        have found := resolved ▸ resolution
        cases frozen with
        | true => exact exactPop _ (.frozen read found)
        | false =>
          by_cases active : address ∈ state.iterators
          · exact exactPop _ (.active read found active)
          · exact exactPop _ (.removed read found active)
    | _ => exact exactPop _ (.wrongKind read (by intro _ same; cases same))

private theorem position_eq {length : Nat} {index : Int} {position : Nat}
    (runs : ListInsertPositions length index position) :
    min length (offsetIndex length index).toNat = position := by
  cases runs with
  | front before =>
    have zero : (offsetIndex length index).toNat = 0 := by omega
    simp [zero]
  | back after => exact Nat.min_eq_left (by omega)
  | inside positive within => exact Nat.min_eq_right (by omega)

private theorem position_run (length : Nat) (index : Int) :
    ListInsertPositions length index (min length (offsetIndex length index).toNat) := by
  have exactAt (position : Nat) (runs : ListInsertPositions length index position) :
      ListInsertPositions length index (min length (offsetIndex length index).toNat) := by
    rw [position_eq runs]
    exact runs
  by_cases front : offsetIndex length index ≤ 0
  · exact exactAt _ (.front front)
  by_cases back : (length : Int) ≤ offsetIndex length index
  · exact exactAt _ (.back back)
  · exact exactAt _ (.inside (by omega) (by omega))

private theorem insertIdx_eq {α : Type} (fields : List α) (position : Nat) (value : α)
    (within : position ≤ fields.length) :
    fields.insertIdx position value = fields.take position ++ value :: fields.drop position := by
  induction fields generalizing position with
  | nil =>
    have empty : position = 0 := by simpa using within
    subst position
    rfl
  | cons head tail ih =>
    cases position with
    | zero => rfl
    | succ index =>
      have le : index ≤ tail.length := Nat.le_of_succ_le_succ within
      simp [ih index le]

private theorem insertFields_agree (index : Int) (value : Value) (fields : List Value)
    (result : Except Error (List Value)) :
    ListInsertFields index value fields result ↔
      .ok (fields.insertIdx (min fields.length (offsetIndex fields.length index).toNat) value) = result := by
  constructor
  · intro ran
    cases ran with
    | inserted position =>
      rw [position_eq position, insertIdx_eq]
      rw [← position_eq position]
      exact Nat.min_le_left ..
  · intro equal
    rw [← equal, insertIdx_eq _ _ _ (Nat.min_le_left ..)]
    exact .inserted (position_run ..)

private theorem insertEdits (state : State) (address : Address) (index : Int) (value : Value)
    (out : Outcome Unit) :
    ListEdits state address (ListInsertFields index value) out ↔
      editList address (fun fields =>
        .ok (fields.insertIdx (min fields.length (offsetIndex fields.length index).toNat) value)) state = out :=
  listEdits_iff_editList state address (insertFields_agree index value) out

theorem listInserts_iff_insertListAt (state : State) (address : Address)
    (index value : Value) (out : Outcome Value) :
    ListInserts state address index value out ↔ insertListAt address index value state = out := by
  constructor
  · intro ran
    cases ran with
    | badIndex converted =>
      simp [insertListAt, conversion_eq converted, fromExcept, bind, EStateM.bind] <;> rfl
    | edit converted edited =>
      simp [insertListAt, conversion_eq converted, fromExcept, bind, EStateM.bind, pure, EStateM.pure,
        (insertEdits ..).mp edited]
      rename_i result
      cases result <;> rfl
  · intro equal
    rw [← equal]
    have converted := conversion_run .listInsertIndexOverflow index
    cases conversion : listMethodIndex .listInsertIndexOverflow index with
    | error error =>
      have rejected : insertListAt address index value state = .error error state := by
        simp [insertListAt, conversion, fromExcept, bind, EStateM.bind] <;> rfl
      rw [rejected]
      exact .badIndex (conversion ▸ converted)
    | ok number =>
      have reached := (insertEdits state address number value _).mpr rfl
      have ran := ListInserts.edit (conversion ▸ converted) reached
      simp only [insertListAt, conversion, fromExcept, bind, EStateM.bind, pure, EStateM.pure]
      cases edited : editList address (fun fields =>
          .ok (fields.insertIdx (min fields.length (offsetIndex fields.length number).toNat) value)) state <;>
        simp only [edited] at ran ⊢ <;> exact ran

end Silmaril.Proofs.Languages.Starlark.Functions.Builtins
