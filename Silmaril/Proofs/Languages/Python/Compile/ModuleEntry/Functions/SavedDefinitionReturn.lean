module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Defs

public section

namespace Silmaril.Proofs.Languages.Python.Compile.ModuleEntry.Functions

open Silmaril.Languages.Python
open Compile.ModuleEntry.Functions

theorem savedDefinitionCollector_readback {scope : Source.Scope} {declaration : List Source.Parameter}
    {source : List Source.Stmt} {parameters : Core.Closure.Parameters (Compile.Closure.frameLayout scope)}
    {saved : Core.Closure.Call.PositionalDefaults parameters}
    (checked : savedDefinitionCollector? scope declaration source = some ⟨parameters, saved⟩) :
    ∃ items, source = [.return_ (some (.tuple items))] ∧
      savedLambdaReturn scope declaration (.tuple items) = true ∧
      Compile.Closure.Body.savedIntCollector? scope declaration = some ⟨parameters, saved⟩ := by
  unfold savedDefinitionCollector? savedDefinitionReturn? at checked
  split at checked
  next items =>
    simp only [Option.bind_some, savedLambdaCollector?] at checked
    split at checked
    · exact ⟨items, rfl, ‹_›, checked⟩
    · contradiction
  next => contradiction

end Silmaril.Proofs.Languages.Python.Compile.ModuleEntry.Functions
