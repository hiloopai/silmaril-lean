module

public import Silmaril.SSA.Krishnaswami.Cat.MonadFreyd.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Cat/MonadFreyd.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe v u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace StrongMonad

open Distributive

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] (T : StrongMonad V)

variable [Distributive V]

section Indexed

variable {Δ Δ' A B C : V}

theorem proof_toFreyd_toIndexed_case (g₁ : Δ ⊗ A ⟶ T.obj C) (g₂ : Δ ⊗ B ⟶ T.obj C) :
    T.toFreyd.toIndexed.case g₁ g₂ = Distributive.case g₁ g₂ := by
  change T.ret (distl Δ A B) ≫ T.ext (desc g₁ g₂) = _
  rw [ret_ext]
  apply case_ext
  · rw [whiskerLeft_inl_distl_assoc, inl_desc, inl_case]
  · rw [whiskerLeft_inr_distl_assoc, inr_desc, inr_case]

end Indexed

end StrongMonad

namespace StrongElgotMonad

open Distributive

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

variable (T : StrongElgotMonad V)

@[local simp] theorem proof_toElgotFreyd_Hom (A B : V) : T.toElgotFreyd.Hom A B = (A ⟶ T.obj B) := rfl

section Unfold

variable {Δ Δ' A B C : V}

theorem proof_hat_eq (g : Δ ⊗ A ⟶ T.obj (B ⊕ₒ A)) :
    T.hat g = lift (fst Δ A) g ≫ T.str Δ (B ⊕ₒ A) ≫
      T.map (distl Δ B A ≫ desc (snd Δ B ≫ inl B (Δ ⊗ A)) (inr B (Δ ⊗ A))) := by
  have hk : Distributive.case (snd (Δ ⊗ A) B ≫ inl B (Δ ⊗ A)) (fst Δ A ▷ A ≫ inr B (Δ ⊗ A)) =
      fst Δ A ▷ (B ⊕ₒ A) ≫ distl Δ B A ≫ desc (snd Δ B ≫ inl B (Δ ⊗ A)) (inr B (Δ ⊗ A)) := by
    apply case_ext
    · rw [inl_case, whisker_exchange_assoc, whiskerLeft_inl_distl_assoc, inl_desc,
        whiskerRight_snd_assoc]
    · rw [inr_case, whisker_exchange_assoc, whiskerLeft_inr_distl_assoc, inr_desc]
  have hl : lift (fst Δ A) g = lift (𝟙 (Δ ⊗ A)) g ≫ fst Δ A ▷ T.obj (B ⊕ₒ A) := by
    ext <;> simp
  rw [StrongElgotMonad.hat, StrongMonad.bind, StrongMonad.ext_ret, hk, hl, Category.assoc,
    StrongMonad.whiskerRight_str_assoc, ← Functor.map_comp]

end Unfold

end StrongElgotMonad

end SSA
