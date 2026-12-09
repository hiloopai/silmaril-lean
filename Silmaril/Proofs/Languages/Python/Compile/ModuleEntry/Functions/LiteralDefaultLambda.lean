module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Defs
import Silmaril.Languages.Python.Compile.Closure.Body.Thms

public section

namespace Silmaril.Proofs.Languages.Python.Compile.ModuleEntry.Functions.LiteralDefaultLambda

open Silmaril.Languages.Python
open Silmaril.Languages.Python.Compile.ModuleEntry.Functions
open Silmaril.Languages.Python.Compile.Closure (frameLayout)

/-- Read back the exact def-style suffix and its source order from the bounded
lambda checker. Selecting local return operands does not evaluate defaults. -/
theorem savedLambdaDefaults_readback {scope : Source.Scope} {declaration : List Source.Parameter}
    {body : Source.Expr} {parameters : Core.Closure.Parameters (frameLayout scope)}
    {saved : Core.Closure.Call.PositionalDefaults parameters}
    (checked : savedLambdaDefaults? scope declaration body = some ⟨parameters, saved⟩) :
    savedLambdaReturn scope declaration body = true ∧
    Compile.Closure.Body.savedIntDefaults? scope declaration = some ⟨parameters, saved⟩ ∧
    (declaration.dropWhile (·.defaultValue.isNone)).mapM (fun parameter => match parameter.defaultValue with
      | some (.integer value) => some (Core.Closure.Value.int value)
      | _ => none) = some saved.values := by
  by_cases returned : savedLambdaReturn scope declaration body = true
  · have signature : Compile.Closure.Body.savedIntDefaults? scope declaration = some ⟨parameters, saved⟩ :=
      by simpa [savedLambdaDefaults?, returned] using checked
    exact ⟨returned, signature, (Compile.Closure.Body.savedIntDefaults_spec signature).2⟩
  · simp [savedLambdaDefaults?, returned] at checked

theorem savedLambdaTuple_items {scope : Source.Scope} {declaration : List Source.Parameter}
    {items : List Source.Expr} (checked : savedLambdaReturn scope declaration (.tuple items) = true) :
    items ≠ [] ∧ items.length ≤ 3 ∧
      ∀ item ∈ items, ∃ formal slot, item = .name formal ∧
        declaration.any (fun parameter => parameter.name == formal) = true ∧
        ∃ binding, Compile.Closure.Body.lowerSlot scope formal = .ok ⟨.local slot, binding⟩ := by
  simp only [savedLambdaReturn, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at checked
  refine ⟨fun empty => by simp [empty] at checked, checked.1.2, ?_⟩
  intro item member
  have localRead := List.all_eq_true.mp checked.2 item member
  cases item <;> simp [savedLambdaLocal] at localRead
  rename_i formal
  refine ⟨formal, ?_⟩
  cases view : Compile.Closure.Body.lowerSlot scope formal with
  | error failure => simp [view] at localRead
  | ok result =>
    rcases result with ⟨slot, binding⟩
    cases slot <;> simp [view] at localRead
    rename_i slot
    exact ⟨slot, rfl, by simpa using localRead, binding, rfl⟩

end Silmaril.Proofs.Languages.Python.Compile.ModuleEntry.Functions.LiteralDefaultLambda
