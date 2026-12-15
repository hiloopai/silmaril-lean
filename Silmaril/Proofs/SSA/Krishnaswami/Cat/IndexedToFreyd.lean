module

public import Silmaril.SSA.Krishnaswami.Cat.IndexedToFreyd.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Cat/IndexedToFreyd.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe w v u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace IndexedFreyd

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

variable (K : IndexedFreyd.{w} V) {Δ Δ' A A' B C D : V}

theorem proof_act_comp (Δ : V) (f : K.Hom A B) (g : K.Hom B C) :
    K.act Δ (K.comp f g) = K.comp (K.act Δ f) (K.act Δ g) := by
  rw [act_comp_eq_bind]
  rw [act, comp, K.reidx_bind, K.bind_assoc, act, K.reidx_bind, reidx_reidx, reidx_reidx,
    K.reidx_pure, K.reidx_pure, whiskerRight_snd, whiskerRight_snd,
    whiskerRight_comp_whiskerRight, whiskerRight_comp_whiskerRight, whiskerRight_fst]

theorem proof_act_assoc (Δ Δ' : V) (f : K.Hom A B) :
    K.comp (K.act (Δ ⊗ Δ') f) (K.pure (α_ Δ Δ' B).hom) =
      K.comp (K.pure (α_ Δ Δ' A).hom) (K.act Δ (K.act Δ' f)) := by
  rw [pure_comp, act_comp_eq_bind, K.reidx_pure]
  simp only [act, K.reidx_bind, K.bind_assoc, reidx_reidx, K.reidx_pure, pure_bind_pure]
  refine K.bind_pure_congr ?_ ?_ f
  · simp
  · ext <;> simp

theorem proof_reidx_snd_copair (Δ : V) (f : K.Hom A C) (g : K.Hom B C) :
    K.reidx (snd Δ (A ⊕ₒ B)) (K.copair f g) =
      K.case (K.reidx (snd Δ A) f) (K.reidx (snd Δ B) g) := by
  have h : snd Δ (A ⊕ₒ B) ≫ lift (toUnit _) (𝟙 _) = toUnit Δ ▷ (A ⊕ₒ B) := by ext; simp
  rw [copair, reidx_reidx, h, K.reidx_case, reidx_reidx, reidx_reidx, whiskerRight_snd,
    whiskerRight_snd]

theorem proof_reidx_lift_toUnit_reidx_snd (f : K.Hom A B) :
    K.reidx (lift (toUnit A) (𝟙 A)) (K.reidx (snd (𝟙_ V) A) f) = f := by
  rw [reidx_reidx, lift_snd, K.reidx_id]

theorem proof_reidx_snd_unit_injective {f g : K.Hom A B}
    (h : K.reidx (snd (𝟙_ V) A) f = K.reidx (snd (𝟙_ V) A) g) : f = g := by
  rw [← K.proof_reidx_lift_toUnit_reidx_snd f, h, K.proof_reidx_lift_toUnit_reidx_snd]

theorem proof_copair_ext {h h' : K.Hom (A ⊕ₒ B) C}
    (hl : K.comp (K.pure (Distributive.inl A B)) h = K.comp (K.pure (Distributive.inl A B)) h')
    (hr : K.comp (K.pure (Distributive.inr A B)) h = K.comp (K.pure (Distributive.inr A B)) h') :
    h = h' := by
  rw [pure_comp, pure_comp] at hl hr
  apply K.proof_reidx_snd_unit_injective
  apply K.case_ext
  · rw [reidx_reidx, reidx_reidx, whiskerLeft_snd, ← reidx_reidx, ← reidx_reidx, hl]
  · rw [reidx_reidx, reidx_reidx, whiskerLeft_snd, ← reidx_reidx, ← reidx_reidx, hr]

end IndexedFreyd

namespace IndexedElgotFreyd

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

variable (K : IndexedElgotFreyd.{w} V) {Δ Δ' A A' B C D : V}

open Distributive (inl inr desc distl)

theorem proof_reidx_snd_dagger (Δ : V) (f : K.Hom A (B ⊕ₒ A)) :
    K.reidx (snd Δ A) (K.dagger f) = K.iter (K.reidx (snd Δ A) f) := by
  have h : snd Δ A ≫ lift (toUnit _) (𝟙 _) = toUnit Δ ▷ A := by ext; simp
  rw [dagger, IndexedFreyd.reidx_reidx, h, K.reidx_iter, IndexedFreyd.reidx_reidx,
    whiskerRight_snd]

theorem proof_snd_comp_desc {Γ : V} (f : A ⟶ C) (g : B ⟶ C) :
    snd Γ (A ⊕ₒ B) ≫ desc f g = Distributive.case (snd Γ A ≫ f) (snd Γ B ≫ g) := by
  apply Distributive.case_ext <;> simp

theorem proof_iter_eq_dagger (g : K.Hom (Δ ⊗ A) (B ⊕ₒ A)) :
    K.iter g = K.dagger (K.bind g (K.pure (Distributive.case
      (snd (Δ ⊗ A) B ≫ inl B (Δ ⊗ A)) (fst Δ A ▷ A ≫ inr B (Δ ⊗ A))))) := by
  have h₁ : lift (fst Δ A) (𝟙 (Δ ⊗ A)) ≫ snd Δ (Δ ⊗ A) = 𝟙 _ := by simp
  rw [K.iter_unif (𝟙 (Δ ⊗ A)) g (K.reidx (snd Δ (Δ ⊗ A)) (K.bind g (K.pure (Distributive.case
      (snd (Δ ⊗ A) B ≫ inl B (Δ ⊗ A)) (fst Δ A ▷ A ≫ inr B (Δ ⊗ A))))))]
  · rw [← K.proof_reidx_snd_dagger, IndexedFreyd.reidx_reidx, h₁, K.reidx_id]
  · rw [IndexedFreyd.reidx_reidx, h₁, K.reidx_id, IndexedFreyd.case_pure, Category.id_comp]

theorem proof_fixpoint (f : K.Hom A (B ⊕ₒ A)) :
    K.dagger f = K.comp f (K.copair (K.pure (𝟙 B)) (K.dagger f)) := by
  apply K.proof_reidx_snd_unit_injective
  rw [K.proof_reidx_snd_dagger, K.iter_fix, K.reidx_comp_left, IndexedFreyd.comp, K.proof_reidx_snd_copair,
    K.proof_reidx_snd_dagger, K.reidx_pure, Category.comp_id, K.reidx_iter,
    IndexedFreyd.reidx_reidx, whiskerRight_snd]

theorem proof_naturality (f : K.Hom A (B ⊕ₒ A)) (g : K.Hom B C) :
    K.comp (K.dagger f) g =
      K.dagger (K.comp f (K.copair (K.comp g (K.pure (inl C A))) (K.pure (inr C A)))) := by
  apply K.proof_reidx_snd_unit_injective
  have h := K.iter_bind (K.reidx (snd (𝟙_ V) A) f) (K.reidx (snd (𝟙_ V) B) g)
  rw [IndexedFreyd.reidx_reidx, whiskerRight_snd] at h
  rw [K.reidx_comp_left, K.proof_reidx_snd_dagger, K.proof_reidx_snd_dagger, K.reidx_comp_left,
    IndexedFreyd.comp, IndexedFreyd.comp, K.proof_reidx_snd_copair, K.reidx_comp_left, K.comp_pure,
    K.reidx_pure, h]

theorem proof_uniformity (f : K.Hom A (B ⊕ₒ A)) (g : K.Hom A' (B ⊕ₒ A')) (h : A ⟶ A')
    (hyp : K.comp f (K.pure (desc (inl B A') (h ≫ inr B A'))) = K.comp (K.pure h) g) :
    K.dagger f = K.comp (K.pure h) (K.dagger g) := by
  rw [K.pure_comp] at hyp ⊢
  have h₁ : lift (fst (𝟙_ V) A) (snd (𝟙_ V) A ≫ h) ≫ snd (𝟙_ V) A' = snd (𝟙_ V) A ≫ h := by simp
  apply K.proof_reidx_snd_unit_injective
  rw [K.proof_reidx_snd_dagger, IndexedFreyd.reidx_reidx, ← h₁, ← IndexedFreyd.reidx_reidx,
    K.proof_reidx_snd_dagger]
  apply K.iter_unif
  rw [IndexedFreyd.reidx_reidx, h₁, ← IndexedFreyd.reidx_reidx, ← hyp, K.reidx_comp_left,
    K.comp_pure, proof_snd_comp_desc, IndexedFreyd.case_pure, Category.assoc, whiskerRight_snd_assoc]

theorem proof_iter_bind_pure_fst (g : K.Hom (Δ ⊗ A) (B ⊕ₒ A)) :
    K.bind (K.iter g) (K.pure (fst Δ A ▷ B)) =
      K.iter (K.bind g (K.pure (Distributive.case
        (fst Δ A ▷ B ≫ inl (Δ ⊗ B) A) (snd (Δ ⊗ A) A ≫ inr (Δ ⊗ B) A)))) := by
  have h := K.iter_bind g (K.pure (𝟙 (Δ ⊗ B)))
  rw [K.reidx_pure, Category.comp_id, IndexedFreyd.pure_bind_pure, IndexedFreyd.case_pure,
    lift_snd_assoc] at h
  exact h

theorem proof_strength (Δ : V) (f : K.Hom A (B ⊕ₒ A)) :
    K.act Δ (K.dagger f) = K.dagger (K.comp (K.act Δ f) (K.pure (distl Δ B A))) := by
  rw [IndexedFreyd.act, K.proof_reidx_snd_dagger, K.proof_iter_bind_pure_fst, K.proof_iter_eq_dagger,
    K.act_comp_eq_bind, K.bind_assoc, K.reidx_pure, IndexedFreyd.pure_bind_pure, K.reidx_pure]
  congr 3
  apply Distributive.case_ext <;>
    simp [Distributive.distl, comp_lift_assoc, whisker_exchange_assoc,
      -MonoidalCategory.tensor_whiskerLeft]

end IndexedElgotFreyd

end SSA
