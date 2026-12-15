module

public import Silmaril.SSA.Krishnaswami.Cat.IndexedToFreyd.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Cat.IndexedToFreyd

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Cat/IndexedToFreyd.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe w v u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace IndexedFreyd

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

variable (K : IndexedFreyd.{w} V) {Δ Δ' A A' B C D : V}

theorem act_comp (Δ : V) (f : K.Hom A B) (g : K.Hom B C) :
    K.act Δ (K.comp f g) = K.comp (K.act Δ f) (K.act Δ g) :=
  proof_act_comp K Δ f g

theorem act_pure (Δ : V) (u : A ⟶ B) : K.act Δ (K.pure u) = K.pure (Δ ◁ u) := by
  rw [act, K.reidx_pure, pure_bind_pure]
  congr 1
  ext <;> simp

theorem act_natural (u : Δ' ⟶ Δ) (f : K.Hom A B) :
    K.comp (K.pure (u ▷ A)) (K.act Δ f) = K.comp (K.act Δ' f) (K.pure (u ▷ B)) := by
  rw [pure_comp, reidx_act, act_comp_eq_bind, K.reidx_pure]

theorem act_unit (f : K.Hom A B) :
    K.comp (K.act (𝟙_ V) f) (K.pure (λ_ B).hom) = K.comp (K.pure (λ_ A).hom) f := by
  rw [pure_comp, act_comp_eq_bind, K.reidx_pure, leftUnitor_hom, leftUnitor_hom,
    whiskerRight_snd, K.bind_pure]

theorem act_assoc (Δ Δ' : V) (f : K.Hom A B) :
    K.comp (K.act (Δ ⊗ Δ') f) (K.pure (α_ Δ Δ' B).hom) =
      K.comp (K.pure (α_ Δ Δ' A).hom) (K.act Δ (K.act Δ' f)) :=
  proof_act_assoc K Δ Δ' f

/-! ### Copairing -/

/-- Weakening a copairing: it is the copairing in the context `Δ` of the weakened components. -/
theorem reidx_snd_copair (Δ : V) (f : K.Hom A C) (g : K.Hom B C) :
    K.reidx (snd Δ (A ⊕ₒ B)) (K.copair f g) =
      K.case (K.reidx (snd Δ A) f) (K.reidx (snd Δ B) g) :=
  proof_reidx_snd_copair K Δ f g

/-- A computation in the context `𝟙_ V ⊗ A` that does not use the unit component. -/
theorem reidx_lift_toUnit_reidx_snd (f : K.Hom A B) :
    K.reidx (lift (toUnit A) (𝟙 A)) (K.reidx (snd (𝟙_ V) A) f) = f :=
  proof_reidx_lift_toUnit_reidx_snd K f

/-- Weakening by the unit object is injective. -/
theorem reidx_snd_unit_injective {f g : K.Hom A B}
    (h : K.reidx (snd (𝟙_ V) A) f = K.reidx (snd (𝟙_ V) A) g) : f = g :=
  proof_reidx_snd_unit_injective K h

theorem inl_copair (f : K.Hom A C) (g : K.Hom B C) :
    K.comp (K.pure (Distributive.inl A B)) (K.copair f g) = f := by
  have h : Distributive.inl A B ≫ lift (toUnit _) (𝟙 _) =
      lift (toUnit A) (𝟙 A ≫ Distributive.inl A B) := by ext; simp
  rw [pure_comp, copair, reidx_reidx, h, K.lift_inl_case, K.reidx_lift_toUnit_reidx_snd]

theorem inr_copair (f : K.Hom A C) (g : K.Hom B C) :
    K.comp (K.pure (Distributive.inr A B)) (K.copair f g) = g := by
  have h : Distributive.inr A B ≫ lift (toUnit _) (𝟙 _) =
      lift (toUnit B) (𝟙 B ≫ Distributive.inr A B) := by ext; simp
  rw [pure_comp, copair, reidx_reidx, h, K.lift_inr_case, K.reidx_lift_toUnit_reidx_snd]

theorem copair_ext {h h' : K.Hom (A ⊕ₒ B) C}
    (hl : K.comp (K.pure (Distributive.inl A B)) h = K.comp (K.pure (Distributive.inl A B)) h')
    (hr : K.comp (K.pure (Distributive.inr A B)) h = K.comp (K.pure (Distributive.inr A B)) h') :
    h = h' :=
  proof_copair_ext K hl hr

/-- Copairing of pure maps is the pure copairing. -/
theorem copair_pure (f : A ⟶ C) (g : B ⟶ C) :
    K.copair (K.pure f) (K.pure g) = K.pure (Distributive.desc f g) := by
  apply K.copair_ext
  · rw [inl_copair, pure_comp, K.reidx_pure, Distributive.inl_desc]
  · rw [inr_copair, pure_comp, K.reidx_pure, Distributive.inr_desc]

/-! ### The Freyd category -/

/-- The Freyd category of an indexed Freyd category (proofs.md §1.7): the computations from `A`
to `B` are the computations of type `B` in the context `A`. -/
def toFreyd : Freyd.{w} V where
  Hom A B := K.Hom A B
  comp {A B _} f g := K.bind f (K.reidx (snd A B) g)
  J v := K.pure v
  act Δ {A B} f := K.bind (K.reidx (snd Δ A) f) (K.pure (fst Δ A ▷ B))
  copair {A B _} f g :=
    K.reidx (lift (toUnit _) (𝟙 _)) (K.case (K.reidx (snd (𝟙_ V) A) f) (K.reidx (snd (𝟙_ V) B) g))
  id_comp f := K.id_comp' f
  comp_id f := K.comp_id' f
  assoc f g h := K.comp_assoc f g h
  J_comp u v := K.pure_comp_pure u v
  act_comp Δ := K.act_comp Δ
  act_J Δ := K.act_pure Δ
  act_natural u f := K.act_natural u f
  act_unit f := K.act_unit f
  act_assoc Δ Δ' := K.act_assoc Δ Δ'
  inl_copair f g := K.inl_copair f g
  inr_copair f g := K.inr_copair f g
  copair_ext hl hr := K.copair_ext hl hr
  zero_ext f g := K.hom_ext_of_zero (𝟙 _) f g

@[simp] theorem toFreyd_Hom (A B : V) : K.toFreyd.Hom A B = K.Hom A B := rfl

theorem toFreyd_comp (f : K.Hom A B) (g : K.Hom B C) :
    K.toFreyd.comp f g = K.bind f (K.reidx (snd A B) g) := rfl

theorem toFreyd_J (v : A ⟶ B) : K.toFreyd.J v = K.pure v := rfl

theorem toFreyd_act (Δ : V) (f : K.Hom A B) :
    K.toFreyd.act Δ f = K.bind (K.reidx (snd Δ A) f) (K.pure (fst Δ A ▷ B)) := rfl

theorem toFreyd_copair (f : K.Hom A C) (g : K.Hom B C) :
    K.toFreyd.copair f g =
      K.reidx (lift (toUnit _) (𝟙 _))
        (K.case (K.reidx (snd (𝟙_ V) A) f) (K.reidx (snd (𝟙_ V) B) g)) := rfl

/-- The operations of `K.toFreyd` are `comp`, `act` and `copair`. -/
theorem toFreyd_comp_eq (f : K.Hom A B) (g : K.Hom B C) : K.toFreyd.comp f g = K.comp f g := rfl

theorem toFreyd_act_eq (Δ : V) (f : K.Hom A B) : K.toFreyd.act Δ f = K.act Δ f := rfl

theorem toFreyd_copair_eq (f : K.Hom A C) (g : K.Hom B C) :
    K.toFreyd.copair f g = K.copair f g := rfl

end IndexedFreyd

namespace IndexedElgotFreyd

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

variable (K : IndexedElgotFreyd.{w} V) {Δ Δ' A A' B C D : V}

open Distributive (inl inr desc distl)

/-- Weakening an iteration: it is the iteration in the context `Δ` of the weakened body.  This
is (F5). -/
theorem reidx_snd_dagger (Δ : V) (f : K.Hom A (B ⊕ₒ A)) :
    K.reidx (snd Δ A) (K.dagger f) = K.iter (K.reidx (snd Δ A) f) :=
  proof_reidx_snd_dagger K Δ f

/-- A pure copairing that does not use the context. -/
theorem snd_comp_desc {Γ : V} (f : A ⟶ C) (g : B ⟶ C) :
    snd Γ (A ⊕ₒ B) ≫ desc f g = Distributive.case (snd Γ A ≫ f) (snd Γ B ≫ g) :=
  proof_snd_comp_desc f g

/-- Iteration in a context `Δ` with state `A` is iteration with no context and state `Δ ⊗ A`,
of the loop body that pairs the new state with the parameter (the `ĝ` of proofs.md §1.5).
This is (E4) with `h = 𝟙`, and (F5). -/
theorem iter_eq_dagger (g : K.Hom (Δ ⊗ A) (B ⊕ₒ A)) :
    K.iter g = K.dagger (K.bind g (K.pure (Distributive.case
      (snd (Δ ⊗ A) B ≫ inl B (Δ ⊗ A)) (fst Δ A ▷ A ≫ inr B (Δ ⊗ A))))) :=
  proof_iter_eq_dagger K g

theorem fixpoint (f : K.Hom A (B ⊕ₒ A)) :
    K.dagger f = K.comp f (K.copair (K.pure (𝟙 B)) (K.dagger f)) :=
  proof_fixpoint K f

theorem naturality (f : K.Hom A (B ⊕ₒ A)) (g : K.Hom B C) :
    K.comp (K.dagger f) g =
      K.dagger (K.comp f (K.copair (K.comp g (K.pure (inl C A))) (K.pure (inr C A)))) :=
  proof_naturality K f g

theorem codiagonal (f : K.Hom A ((B ⊕ₒ A) ⊕ₒ A)) :
    K.dagger (K.comp f (K.pure (desc (𝟙 (B ⊕ₒ A)) (inr B A)))) = K.dagger (K.dagger f) := by
  apply K.reidx_snd_unit_injective
  rw [K.reidx_snd_dagger, K.reidx_snd_dagger, K.reidx_snd_dagger, K.iter_codiag,
    K.reidx_comp_left, K.comp_pure, snd_comp_desc, Category.comp_id]

theorem uniformity (f : K.Hom A (B ⊕ₒ A)) (g : K.Hom A' (B ⊕ₒ A')) (h : A ⟶ A')
    (hyp : K.comp f (K.pure (desc (inl B A') (h ≫ inr B A'))) = K.comp (K.pure h) g) :
    K.dagger f = K.comp (K.pure h) (K.dagger g) :=
  proof_uniformity K f g h hyp

/-- Iteration remembers its parameter (compare proofs.md, Lemma 1.5): running the loop and then
pairing the result with the parameter is the loop whose body pairs its exit value with the
parameter.  This is (E2) with the pure continuation `⌈𝟙⌉`. -/
theorem iter_bind_pure_fst (g : K.Hom (Δ ⊗ A) (B ⊕ₒ A)) :
    K.bind (K.iter g) (K.pure (fst Δ A ▷ B)) =
      K.iter (K.bind g (K.pure (Distributive.case
        (fst Δ A ▷ B ≫ inl (Δ ⊗ B) A) (snd (Δ ⊗ A) A ≫ inr (Δ ⊗ B) A)))) :=
  proof_iter_bind_pure_fst K g

theorem strength (Δ : V) (f : K.Hom A (B ⊕ₒ A)) :
    K.act Δ (K.dagger f) = K.dagger (K.comp (K.act Δ f) (K.pure (distl Δ B A))) :=
  proof_strength K Δ f

/-- The Freyd category with iteration of an indexed Elgot Freyd category (proofs.md §1.7). -/
def toElgotFreyd : ElgotFreyd.{w} V where
  toFreyd := K.toIndexedFreyd.toFreyd
  dagger {A _} f := K.reidx (lift (toUnit _) (𝟙 _)) (K.iter (K.reidx (snd (𝟙_ V) A) f))
  fixpoint f := K.fixpoint f
  naturality f g := K.naturality f g
  codiagonal f := K.codiagonal f
  uniformity f g h hyp := K.uniformity f g h hyp
  strength Δ := K.strength Δ

theorem toElgotFreyd_toFreyd : K.toElgotFreyd.toFreyd = K.toIndexedFreyd.toFreyd := rfl

theorem toElgotFreyd_dagger (f : K.Hom A (B ⊕ₒ A)) :
    K.toElgotFreyd.dagger f =
      K.reidx (lift (toUnit _) (𝟙 _)) (K.iter (K.reidx (snd (𝟙_ V) A) f)) := rfl

/-- The iteration operator of `K.toElgotFreyd` is `dagger`. -/
theorem toElgotFreyd_dagger_eq (f : K.Hom A (B ⊕ₒ A)) :
    K.toElgotFreyd.dagger f = K.dagger f := rfl

end IndexedElgotFreyd

end SSA
