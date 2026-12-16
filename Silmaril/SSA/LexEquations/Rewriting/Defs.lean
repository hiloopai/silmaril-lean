module

public import Silmaril.SSA.LexEquations.Substitution.Thms
public import Silmaril.SSA.Krishnaswami.Trans.Denot.Thms
public import Silmaril.SSA.Krishnaswami.Lab.Sound.Thms

/-! # Rewriting in one of Neel Krishnaswami's indexed models

The images may have effects. Comparison uses the computation hom-set even
for pure images, so no faithfulness assumption on the pure embedding is needed.
-/

@[expose] public section

namespace SSA.LexEquations

universe u v w

open CategoryTheory

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
  {S : Sig} {K : IndexedElgotFreyd.{w} V} {Γ Δ : Ctx S} {γ : Bounds Γ}

/-- Equality at each substituted position in the specified interpretation. -/
def Images.DenoteEq (I : Interp S K) (σ θ : Images γ Δ) : Prop :=
  ∀ ⦃A : S.Ty⦄ (x : Var Γ A), I.interp (σ x) = I.interp (θ x)

open MonoidalCategory CartesianMonoidalCategory in
/-- Evaluate the images from oldest to newest into the context product.
The cons clause is the pair clause of Krishnaswami's `Interp.interp`. -/
def Images.denote (I : Interp S K) :
    {Γ : Ctx S} → {γ : Bounds Γ} → Images γ Δ → K.Hom (I.ctx Δ) (I.ctx Γ)
  | [], _, _ => K.pure (toUnit _)
  | _ :: _, γ, σ =>
      K.bind (Images.denote I (γ := fun _ x => γ (.s x)) (fun _ x => σ (.s x)))
        (K.bind (K.reidx (fst _ _) (I.interp (σ .z)))
          (K.pure (CartesianMonoidalCategory.lift (fst _ _ ≫ snd _ _) (snd _ _))))

end SSA.LexEquations
