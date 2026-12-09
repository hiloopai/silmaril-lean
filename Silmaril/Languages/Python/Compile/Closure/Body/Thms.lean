module

public import Silmaril.Languages.Python.Compile.Closure.Body.Defs
import Silmaril.Proofs.Languages.Python.Compile.Closure.Body.Arity
import Silmaril.Proofs.Languages.Python.Compile.Closure.Body.Paths
import Silmaril.Proofs.Languages.Python.Compile.Closure.Body.SavedIntegerSuffix

/-! # Call and parameter arity of lowered closure bodies -/

public section
namespace Silmaril.Languages.Python.Compile.Closure.Body

/-- Source lowering certifies the same suffix that module publication checks
and retains its exact source order. -/
theorem savedIntDefaults_spec {scope : Source.Scope} {declaration : List Source.Parameter}
    {parameters : Core.Closure.Parameters (frameLayout scope)}
    {saved : Core.Closure.Call.PositionalDefaults parameters}
    (signature : savedIntDefaults? scope declaration = some ⟨parameters, saved⟩) :
    saved.integerSuffixProfile = true ∧
    (declaration.dropWhile (·.defaultValue.isNone)).mapM (fun parameter => match parameter.defaultValue with
      | some (.integer value) => some (Core.Closure.Value.int value)
      | _ => none) = some saved.values :=
  Proofs.Languages.Python.Compile.Closure.Body.savedIntDefaults_spec signature

theorem savedIntCollector_spec {scope : Source.Scope} {declaration : List Source.Parameter}
    {parameters : Core.Closure.Parameters (frameLayout scope)}
    {saved : Core.Closure.Call.PositionalDefaults parameters}
    (signature : savedIntCollector? scope declaration = some ⟨parameters, saved⟩) :
    ∃ fixed, saved.collectorFixed? = some fixed ∧ savedIntValues? declaration.dropLast = some fixed.values :=
  Proofs.Languages.Python.Compile.Closure.Body.savedIntCollector_spec signature

theorem ArgumentsTranslation.length {scope : Source.Scope} {sources targets}
    (translated : ArgumentsTranslation scope sources targets) : targets.length = sources.length :=
  Proofs.Languages.Python.Compile.Closure.Body.arguments_length translated

theorem TaggedArgumentsTranslation.length {scope : Source.Scope} {sources targets}
    (translated : TaggedArgumentsTranslation scope sources targets) : targets.length = sources.length :=
  Proofs.Languages.Python.Compile.Closure.Body.tagged_arguments_length translated

theorem Translation.ordinary {tree : Source.ScopeTree} {start : Nat} {source : List Source.Stmt}
    {code : Code (frameLayout tree.scope)} (translated : Translation tree start source code) :
    tree.scope.context.containsYield = false :=
  Proofs.Languages.Python.Compile.Closure.Body.ordinary translated

theorem Translation.ordinaryChild {tree : Source.ScopeTree} {start : Nat} {source : List Source.Stmt}
    {code : Code (frameLayout tree.scope)} (translated : Translation tree start source code)
    {emittedPath : Source.BlockPath} (member : emittedPath ∈ code.childPaths) :
    ∃ relative block, tree.atPath relative = some block ∧
      emittedPath = tree.scope.context.path ++ relative ∧ block.context.containsYield = false :=
  Proofs.Languages.Python.Compile.Closure.Body.ordinaryChild translated member

theorem Compiled.parameter_count {source : Source.Module} (compiled : Compiled source) :
    compiled.parameters.slots.length = compiled.declaration.length := by
  simpa using congrArg List.length compiled.parameterOrder

theorem Compiled.paths_distinct {source : Source.Module} (compiled : Compiled source) :
    compiled.paths.Nodup :=
  Proofs.Languages.Python.Compile.Closure.Body.paths_distinct compiled

end Silmaril.Languages.Python.Compile.Closure.Body
