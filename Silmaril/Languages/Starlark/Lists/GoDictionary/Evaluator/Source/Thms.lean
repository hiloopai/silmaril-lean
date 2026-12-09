module

public import Silmaril.Languages.Starlark.Lists.GoDictionary.Evaluator.Source.Defs
import Silmaril.Proofs.Languages.Starlark.Lists.GoDictionary.Evaluator.Source.Refinement

public section

namespace Silmaril.Languages.Starlark.Lists.GoDictionary.Evaluator.Source

/-- An admitted outer read assigns the same value in the same reached store. -/
theorem assign_refines (program : Functions.Program) (host : Modules.Catalog) (seed : TextHash.Seed)
    (name : String) (expression : Functions.Lowering.Expr) (state : State) (out : Modules.Result Unit)
    (observed : (assign program seed name expression state).toCanonical = some out) :
    Modules.runCommand program host (.exec (.assignExpr name expression)) state = out :=
  Proofs.Languages.Starlark.Lists.GoDictionary.Evaluator.Source.assign_refines program host seed
    name expression state out observed

/-- An admitted subscript write and its reached errors agree with the canonical command. -/
theorem assignIndex_refines (program : Functions.Program) (host : Modules.Catalog) (seed : TextHash.Seed)
    (receiver subscript rhs : Functions.Lowering.Expr) (state : State) (out : Modules.Result Unit)
    (observed : (assignIndex program seed receiver subscript rhs state).toCanonical = some out) :
    Modules.runCommand program host (.exec (.setIndexExpr receiver subscript rhs)) state = out :=
  Proofs.Languages.Starlark.Lists.GoDictionary.Evaluator.Source.assignIndex_refines program host seed
    receiver subscript rhs state out observed

/-- Module execution with a supplied catalog refines the canonical result
and reached state, including when a loaded dictionary is frozen. -/
theorem initialize_refines (program : Functions.Program) (host : Modules.Catalog) (seed : TextHash.Seed)
    (source : Modules.Source) (caller : State) (out : Modules.Result Modules.Published)
    (observed : (initializeModule program host seed source caller).toCanonical = some out) :
    Modules.initializeModule program host source caller = out :=
  Proofs.Languages.Starlark.Lists.GoDictionary.Evaluator.Source.initialize_refines program host seed
    source caller out observed

/-- A projected result agrees with canonical source execution, including
publication, the first runtime error, and the full reached store. -/
theorem runUtf8_refines (seed : TextHash.Seed) (source : ByteArray)
    (out : Modules.Result Modules.Published)
    (observed : (runUtf8 seed source).map Result.toCanonical = .ok (some out)) :
    Frontend.Module.runUtf8 source = .ok out :=
  Proofs.Languages.Starlark.Lists.GoDictionary.Evaluator.Source.runUtf8_refines seed source out observed

end Silmaril.Languages.Starlark.Lists.GoDictionary.Evaluator.Source
