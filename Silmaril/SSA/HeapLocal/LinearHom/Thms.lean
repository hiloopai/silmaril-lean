module

public import Silmaril.SSA.HeapLocal.Power.Thms

import Silmaril.Proofs.SSA.HeapLocal.LinearHom

@[expose] public section

namespace Silmaril.SSA.HeapLocal.Algebra

open _root_.SSA HeapSlice CategoryTheory
variable {A H : Type} [DecidableEq A] [Infinite A] [NomSepAlg A H] [Store A H] {b : Bool}
  {X Y Z W : Alg A H b} {U V : Family A H}

theorem apply_effect (u : Arr b U V) (k : Hom V (homBase Y Z)) :
    applyHom Y Z (u.comp ((map b k).comp (homAct Y Z))) =
      pull Z (rctx u Y.A) (applyHom Y Z k) :=
  Proofs.apply_effect u k

theorem hom_unit (Y Z : Alg A H b) :
    (HeapLocal.unit b (homBase Y Z)).comp (homAct Y Z) = Hom.id (homBase Y Z) :=
  Proofs.hom_unit Y Z

theorem hom_assoc (Y Z : Alg A H b) :
    (extend (Hom.id (T b (homBase Y Z)))).comp (homAct Y Z) =
      (map b (homAct Y Z)).comp (homAct Y Z) :=
  Proofs.hom_assoc Y Z

theorem linear_apply_iff (f : Hom X.A (homBase Y Z)) :
    LinearLeft X Y.A Z (applyHom Y Z f) ↔
      (map b f).comp (homAct Y Z) = (act X).comp f :=
  Proofs.linear_apply_iff f

/-- The algebra of finitely supported separating maps linear in their argument. -/
noncomputable def homAlg (Y Z : Alg A H b) : Alg A H b :=
  ⟨homBase Y Z, homAct Y Z, hom_unit Y Z, hom_assoc Y Z⟩

noncomputable def transpose {k : Hom (tensor X.A Y.A) Z.A} (h : Bilinear X Y Z k) :
    X ⟶ homAlg Y Z :=
  ⟨curryLin Y Z h.2, (linear_apply_iff _).mp h.1⟩

noncomputable def untranspose (k : X ⟶ homAlg Y Z) : Hom (tensor X.A Y.A) Z.A :=
  applyHom Y Z (underlying k)

theorem untranspose_bilinear (k : X ⟶ homAlg Y Z) : Bilinear X Y Z (untranspose k) :=
  ⟨(linear_apply_iff _).mpr (action_map k), applyHom_linear Y Z _⟩

theorem untranspose_injective : Function.Injective (untranspose (X := X) (Y := Y) (Z := Z)) :=
  fun _ _ h => hom_ext (applyHom_injective Y Z h)

theorem untranspose_transpose {k : Hom (tensor X.A Y.A) Z.A} (h : Bilinear X Y Z k) :
    untranspose (transpose h) = k := rfl

theorem untranspose_comp (f : W ⟶ X) (k : X ⟶ homAlg Y Z) :
    untranspose (f ≫ k) = (tensorMap (underlying f) (Hom.id Y.A)).comp (untranspose k) := rfl

/-- Currying and uncurrying for the separating tensor of algebras. -/
noncomputable def closedEquiv (X Y Z : Alg A H b) :
    (tensorAlg X Y ⟶ Z) ≃ (X ⟶ homAlg Y Z) where
  toFun f := transpose (restrict_bilinear f)
  invFun k := tensorDesc (untranspose_bilinear k)
  left_inv f := tensor_ext (tensor_fac (untranspose_bilinear (transpose (restrict_bilinear f))))
  right_inv k := untranspose_injective (tensor_fac (untranspose_bilinear k))

theorem untranspose_closed (f : tensorAlg X Y ⟶ Z) :
    untranspose (closedEquiv X Y Z f) = restrict f := rfl

theorem restrict_closed (k : X ⟶ homAlg Y Z) :
    restrict ((closedEquiv X Y Z).symm k) = untranspose k :=
  tensor_fac (untranspose_bilinear k)

theorem eval_bilinear (Y Z : Alg A H b) : Bilinear (homAlg Y Z) Y Z (eval Y Z) :=
  untranspose_bilinear (𝟙 (homAlg Y Z))

end Silmaril.SSA.HeapLocal.Algebra
