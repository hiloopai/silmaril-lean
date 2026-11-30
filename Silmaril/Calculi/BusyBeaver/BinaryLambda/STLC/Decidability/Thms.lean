module

public import Silmaril.Calculi.BusyBeaver.BinaryLambda.STLC.Decidability.Defs
import Silmaril.Proofs.Calculi.BusyBeaver.BinaryLambda.STLC.Decidability

/-! # Decidability of simple typability

The finite search uses one atomic type and at most one arrow along a type path
for each abstraction or application in the program. The proof takes any typing
derivation, keeps its demanded arrows, and collapses all other types to one atom.
Children of a retained arrow are strictly shallower in the original types,
so a single path visits distinct demands and its length is bounded.
-/

public section

namespace Silmaril.Calculi.BusyBeaver.BinaryLambda.STLC

open Cslib.LambdaCalculus.LocallyNameless.Stlc (Ty)

/-- The context size is the least depth at which the term is well scoped. -/
theorem contextSize_le_iff (term : Term) (depth : Nat) :
    contextSize term ≤ depth ↔ WellScoped depth term := Proofs.contextSize_le_iff term depth

/-- A typable term has a typing over one atom with a minimal context and bounded type depth. -/
theorem typable_iff_bounded (term : Term) :
    Typable Nat term ↔ ∃ (Δ : List (Ty Unit)) (T : Ty Unit),
      Δ.length = contextSize term ∧ (∀ A ∈ Δ, typeDepth A ≤ arrowCount term) ∧
      typeDepth T ≤ arrowCount term ∧ HasType Δ term T :=
  Proofs.typable_iff_bounded term

/-- The finite search decides Appendix A typability, with `Nat` as the atomic type supply. -/
theorem isTypable_iff (term : Term) : isTypable term = true ↔ Typable Nat term :=
  Proofs.isTypable_iff term

/-- The empty-context test is sound and complete for closed simple typability. -/
theorem isClosedTypable_iff (term : Term) :
    isClosedTypable term = true ↔ ClosedTypable Nat term :=
  Proofs.isClosedTypable_iff term

instance (term : Term) : Decidable (Typable Nat term) :=
  decidable_of_iff (isTypable term = true) (isTypable_iff term)

instance (term : Term) : Decidable (ClosedTypable Nat term) :=
  decidable_of_iff (isClosedTypable term = true) (isClosedTypable_iff term)

end Silmaril.Calculi.BusyBeaver.BinaryLambda.STLC
