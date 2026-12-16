module

public import Silmaril.SSA.CalculusInstitution.KleisliImageSequences

/-! # Interpretations in a sequence of indexed Elgot Freyd computations -/

@[expose] public section

namespace Silmaril.SSA.CalculusInstitution.Freyd.KleisliImage

open CategoryTheory MonoidalCategory
open _root_.SSA (Sig IndexedElgotFreyd Distributive Interp)

universe u v w
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
  {S T : Sig} {E : IndexedElgotFreyd.{w} V}

/-- Evaluate all effectful primitives at the same coordinate. Pure
instructions and base sorts are common to all coordinates. -/
def point (I : Interp S (sequences E)) (n : ℕ) : Interp S E :=
  ⟨I.base, I.pop, fun e => (I.eop e).val n⟩

theorem point_constant (I : Interp S E) (n : ℕ) : point (constantInterp E I) n = I := rfl

variable (I : Interp S (sequences E)) (n : ℕ)

theorem point_ctx : ∀ Γ, (point I n).ctx Γ = I.ctx Γ
  | [] => rfl
  | A :: Γ => congrArg (fun X => X ⊗ I.ty A) (point_ctx Γ)

private theorem point_retype {A B A' B' : V} (s : A = A') (t : B = B')
    (x : (sequences E).Hom A' B') :
    (retype (sequences E).Hom s t x).val n = retype E.Hom s t (x.val n) := by
  cases s; cases t; rfl

theorem point_restrict (f : SigMap T S) : point (restrict f I) n = restrict f (point I n) :=
  interp_ext rfl (fun _ => .rfl) (fun p => heq_of_eq (point_retype n
    ((restrict_ty f I _).trans (congrArg I.ty (f.esrc p)))
    ((restrict_ty f I _).trans (congrArg I.ty (f.etrg p))) (I.eop (f.eop p))))

end Silmaril.SSA.CalculusInstitution.Freyd.KleisliImage
