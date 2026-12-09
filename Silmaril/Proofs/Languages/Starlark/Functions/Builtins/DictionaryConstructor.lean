module

public import Silmaril.Languages.Starlark.Functions.Builtins.DictionaryConstructor.Operational.Defs
import Silmaril.Languages.Starlark.Functions.Builtins.DictionaryUpdate.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.Builtins

open Silmaril.Languages.Starlark.Functions.Builtins
open Silmaril.Languages.Starlark.Functions
open Silmaril.Languages.Starlark.Lists

private theorem constructs_result (state : State) (actual : Actual) :
    ConstructsDict state actual (constructDict actual state) := by
  unfold constructDict
  split
  · exact .arity (by assumption)
  · rename_i permitted
    have fit := Nat.le_of_not_gt permitted
    have updates run := (dictUpdates_iff_updateCall state.heap.size (dictBuilder state) actual run).mpr
    cases h : updateCall state.heap.size actual (dictBuilder state) with
    | error => exact .writeFault fit (updates _ h)
    | ok answer built =>
      have ran := updates _ h
      have receiver : ∃ entries, (dictBuilder state).heap[state.heap.size]? = some ⟨.dict entries, false⟩ :=
        ⟨[], Array.getElem?_push_size⟩
      obtain ⟨rows, final⟩ := dictUpdates_keeps_receiver ran receiver
      change built.heap[state.heap.size]? = some ⟨.dict rows, false⟩ at final
      have read : dictEntries state.heap.size built = .ok rows built := by
        simp [dictEntries, projectCell, getCell, final, bind, EStateM.bind, pure, EStateM.pure]
      simp only [commitDictBuilder, read]
      exact .success fit ran read

theorem constructsDict_iff (state : State) (actual : Actual) (out : Outcome Value) :
    ConstructsDict state actual out ↔ constructDict actual state = out := by
  constructor
  · intro run
    cases run with
    | arity extra => simp only [constructDict, ite_eq_left extra]
    | writeFault fit ran =>
      simp only [constructDict, ite_eq_right (Nat.not_lt.mpr fit), (dictUpdates_iff_updateCall ..).mp ran, commitDictBuilder]
    | success fit ran read =>
      simp only [constructDict, ite_eq_right (Nat.not_lt.mpr fit), (dictUpdates_iff_updateCall ..).mp ran, commitDictBuilder, read]
  · intro h
    exact h ▸ constructs_result state actual

theorem construct_error {state final : State} {actual : Actual} {error : Error}
    (run : ConstructsDict state actual (.error error final)) : final = state := by
  cases run <;> rfl

theorem construct_layout {state final : State} {actual : Actual} {value : Value}
    (run : ConstructsDict state actual (.ok value final)) :
    ∃ rows written answer read,
      DictUpdates state.heap.size (dictBuilder state) actual (.ok answer written) ∧
      dictEntries state.heap.size written = .ok rows read ∧
      value = .dict state.heap.size ∧ final = { state with heap := state.heap.push ⟨.dict rows, false⟩ } := by
  cases run with
  | success _ writes read => exact ⟨_, _, _, _, writes, read, rfl, rfl⟩

end Silmaril.Proofs.Languages.Starlark.Functions.Builtins
