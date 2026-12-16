module

public import Silmaril.SSA.StrongIndexed.Closed.Copowers
public import Silmaril.SSA.StrongIndexed.Closed.Hom

public section

namespace Silmaril.SSA.StrongIndexed.Closed.Proofs

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open _root_.SSA (StrongMonad)

universe u v
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V]
variable {T : StrongMonad V} {Γ Δ : V} {P Q R : T.toMonad.Algebra}

private theorem split_nest (f : Arr Δ P Q) (g : Arr Γ Q R) :
    (comp (reidx (snd Γ Δ) f) (reidx (fst Γ Δ) g)).val = nest f.val g.val := by
  have h : lift (fst (Γ ⊗ Δ) P.A) (snd Γ Δ ▷ _ ≫ f.val) ≫ fst Γ Δ ▷ Q.A =
      (α_ Γ Δ P.A).hom ≫ Γ ◁ f.val := by
    apply hom_ext
    · simp
    · have k : (α_ Γ Δ P.A).hom ≫ snd Γ (Δ ⊗ P.A) = snd Γ Δ ▷ P.A := by ext <;> simp
      rw [Category.assoc (α_ Γ Δ P.A).hom, whiskerLeft_snd, ← Category.assoc (α_ Γ Δ P.A).hom, k]
      simp
  simp only [comp, seq, reidx, nest, ← Category.assoc, h]

variable [MonoidalClosed V]

theorem power_comp (f : Arr Γ P (power Δ Q)) :
    comp (reidx (fst Γ Δ) f) (reidx (snd Γ Δ) (eval Δ Q)) =
      exchange P Q Γ Δ (flatten Δ Γ P Q f) := by
  have k : flatten Δ Γ P Q f = comp (reidx (snd Δ Γ) f) (reidx (fst Δ Γ) (eval Δ Q)) :=
    Subtype.ext (split_nest f _).symm
  change _ = reidx _ (flatten Δ Γ P Q f)
  rw [k, reidx_comp]
  simp [reidx, ← comp_whiskerRight_assoc, swap]

theorem copower_comp [Limits.HasCoequalizers T.toMonad.Algebra] (g : Arr Γ (copower Δ P) Q) :
    comp (reidx (snd Γ Δ) (coeval Δ P)) (reidx (fst Γ Δ) g) = uncop Δ P Γ Q g :=
  Subtype.ext ((split_nest _ g).trans (uncop_val _ _ g).symm)

end Silmaril.SSA.StrongIndexed.Closed.Proofs
