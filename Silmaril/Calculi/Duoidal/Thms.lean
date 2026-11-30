module

public import Silmaril.Calculi.Duoidal.Interpretation
import Silmaril.Proofs.Calculi.Duoidal.Soundness

/-! # Soundness of the duoidal calculus -/

public section

namespace Silmaril.Calculi.Duoidal

universe u v w x

variable {S : Signature.{u, v}} {O : Type w} {Γ : Context S}
variable {A B : Obj S.Atom} {f g : Term S A B}

/-- Derivable equations hold in any duoidal category that satisfies the
equational premises. -/
theorem Eqv.sound {M : Model.{w, x} O} (E : Interpretation S M)
    (valid : E.SatisfiesEquations Γ) (h : Eqv Γ f g) : E.eval f = E.eval g :=
  Proofs.eqv_sound E valid h

/-- A derivable refinement orders the denotations from left to right in
their shared semantic hom. -/
theorem Refines.sound (M : PosModel.{w, x} O) (E : Interpretation S M.toModel)
    (valid : Satisfies M E Γ) (h : Refines Γ f g) : M.le (E.eval f) (E.eval g) :=
  Proofs.refines_sound M E valid h

/-- Mutual refinement yields equality of denotations by hom antisymmetry. -/
theorem Refines.sound_antisymm (M : PosModel.{w, x} O) (E : Interpretation S M.toModel)
    (valid : Satisfies M E Γ) (h : Refines Γ f g) (k : Refines Γ g f) : E.eval f = E.eval g :=
  M.le_antisymm (h.sound M E valid) (k.sound M E valid)

end Silmaril.Calculi.Duoidal
