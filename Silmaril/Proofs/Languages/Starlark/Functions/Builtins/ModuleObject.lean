module

public import Silmaril.Languages.Starlark.Functions.Builtins.ModuleObject.Operational.Defs

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.Builtins.ModuleObject

open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Functions
open Builtins.ModuleObject

theorem call_iff (actual : Actual) (state : State) (out : Outcome Value) :
    Calls actual state out ↔ call actual state = out := by
  constructor
  · intro h
    cases h with
    | refused h => simp [call, h]
    | created h => simp [call, h, Builtins.ModuleObject.allocate]
  · intro h
    cases hu : unpack actual with
    | error err => exact (by simpa [call, hu] using h : _ = out) ▸ .refused hu
    | ok pair =>
      obtain ⟨name, fields⟩ := pair
      have hc := Calls.created (state := state) hu
      simp only [call, hu] at h
      unfold Builtins.ModuleObject.allocate at h
      exact h ▸ hc

theorem field_exact (state : State) (name : Array UInt8) (fields : List (String × Value))
    (selector : Attribute) (value : Value)
    (found : fields.find? (fun field => field.1 == selector.name) = some (selector.name, value)) :
    let after := { state with heap := state.heap.push ⟨.moduleObj name fields, false⟩ }
    selector.select [.moduleObj state.heap.size] after = .ok value after := by
  change Attribute.finishSelection (.moduleObj state.heap.size) _
    (Heap.objectAttr (state.heap.push ⟨.moduleObj name fields, false⟩) state.heap.size selector.name) = _
  have read : Heap.objectAttr (state.heap.push ⟨.moduleObj name fields, false⟩) state.heap.size selector.name = .ok value := by
    simp [Heap.objectAttr, Heap.objectData, found, bind, Except.bind, pure, Except.pure]
  rw [read]
  cases value <;> rfl

theorem ordered (actual : Actual) : (members actual).Pairwise (fun a b => a.1 ≤ b.1) := by
  unfold members
  simpa only [decide_eq_true_eq] using
    (List.pairwise_mergeSort (le := fun (a b : String × Value) => decide (a.1 ≤ b.1))
      (by simp only [decide_eq_true_eq]; exact fun _ _ _ => Std.le_trans)
      (by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact fun _ _ => Std.le_total)
      (actual.keywords.foldl put []))

end Silmaril.Proofs.Languages.Starlark.Functions.Builtins.ModuleObject
