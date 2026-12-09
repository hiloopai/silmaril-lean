module

public import Silmaril.Languages.Python.Compile.Closure.Body.Defs
import Silmaril.Languages.Python.Core.Closure.Call.PositionalDefaults.Thms

public section
namespace Silmaril.Proofs.Languages.Python.Compile.Closure.Body

open Silmaril.Languages.Python
open Compile.Closure (frameLayout)
open Compile.Closure.Body (savedIntDefaults?)

theorem savedIntDefaults_spec {scope : Source.Scope} {declaration : List Source.Parameter}
    {parameters : Core.Closure.Parameters (frameLayout scope)}
    {saved : Core.Closure.Call.PositionalDefaults parameters}
    (signature : savedIntDefaults? scope declaration = some ⟨parameters, saved⟩) :
    saved.integerSuffixProfile = true ∧
    (declaration.dropWhile (·.defaultValue.isNone)).mapM (fun parameter => match parameter.defaultValue with
      | some (.integer value) => some (Core.Closure.Value.int value)
      | _ => none) = some saved.values := by
  unfold savedIntDefaults? at signature
  split at signature <;> try contradiction
  obtain ⟨literals, valuesEq, signature⟩ := Option.bind_eq_some_iff.mp signature
  obtain ⟨_, _, signature⟩ := Option.bind_eq_some_iff.mp signature
  dsimp only at signature
  split at signature <;> try contradiction
  split at signature <;> try contradiction
  rename_i valid
  cases signature
  exact ⟨valid, valuesEq⟩

theorem savedIntCollector_spec {scope : Source.Scope} {declaration : List Source.Parameter}
    {parameters : Core.Closure.Parameters (frameLayout scope)}
    {saved : Core.Closure.Call.PositionalDefaults parameters}
    (signature : Compile.Closure.Body.savedIntCollector? scope declaration = some ⟨parameters, saved⟩) :
    ∃ fixed, saved.collectorFixed? = some fixed ∧
      Compile.Closure.Body.savedIntValues? declaration.dropLast = some fixed.values := by
  unfold Compile.Closure.Body.savedIntCollector? at signature
  obtain ⟨rest, _, signature⟩ := Option.bind_eq_some_iff.mp signature
  split at signature <;> try contradiction
  dsimp only at signature
  split at signature <;> try contradiction
  obtain ⟨literals, valuesEq, signature⟩ := Option.bind_eq_some_iff.mp signature
  obtain ⟨_, _, signature⟩ := Option.bind_eq_some_iff.mp signature
  split at signature <;> try contradiction
  split at signature <;> try contradiction
  rename_i witnessed
  cases signature
  obtain ⟨fixed, found⟩ := Option.isSome_iff_exists.mp witnessed
  exact ⟨fixed, found, valuesEq.trans (congrArg some (Core.Closure.Call.PositionalDefaults.collectorFixed_values found).symm)⟩

end Silmaril.Proofs.Languages.Python.Compile.Closure.Body
