module

public import Silmaril.Logic.Lem.Elaboration.Layout.Trace
import Silmaril.Proofs.Logic.Lem.Elaboration.Trace

/-! # Coverage of declarations excluded from the runtime jobs -/

public section
namespace Silmaril.Logic.Lem.Elaboration

theorem Trace.locate {t s ds u jobs sites d path} (trace : Trace t s ds u jobs sites)
    (off : recorded t d = true) (src : Occurs d s.path ds path) :
    ∃ scope span, scope.path = path ∧ (scope, ⟨span, d⟩) ∈ sites :=
  Proofs.locateRecorded trace off src

end Silmaril.Logic.Lem.Elaboration
