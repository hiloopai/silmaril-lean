module

public import Silmaril.Compiler.C.Compact.Flow.Defs
import Silmaril.Proofs.Compiler.C.CompactFlow

public section
namespace Silmaril.Compiler.C.Compact

/-- Conservative adaptation of compact signed-int bodies, for every initial slot array:
return values and stops agree, and the shared shell never falls through. The old
codec, recognizer, evaluator and explorer evidence keep their existing definitions. -/
theorem Body.run_toFlow (body : Body) (slots : Array Int) :
    observeFlow (body.toFlow.run flowSemantics slots) = (body.run slots).map some :=
  Proofs.Compiler.C.CompactFlow.run_toFlow body slots

end Silmaril.Compiler.C.Compact
