module

public import Silmaril.SSA.Krishnaswami.Cat.Freyd.Thms
public import Silmaril.SSA.Krishnaswami.Cat.IndexedFreyd.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Cat/FreydToIndexed.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe w v u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace Freyd

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

variable (F : Freyd.{w} V)

theorem proof_J_comp_comp {A B C D : V} (u : A ⟶ B) (v : B ⟶ C) (f : F.Hom C D) :
    F.comp (F.J u) (F.comp (F.J v) f) = F.comp (F.J (u ≫ v)) f := by
  rw [F.J_comp, F.assoc]

theorem proof_act_natural_assoc {Δ' Δ A B C : V} (u : Δ' ⟶ Δ) (f : F.Hom A B) (k : F.Hom (Δ ⊗ B) C) :
    F.comp (F.J (u ▷ A)) (F.comp (F.act Δ f) k) =
      F.comp (F.act Δ' f) (F.comp (F.J (u ▷ B)) k) := by
  rw [← F.assoc, F.act_natural, F.assoc]

theorem proof_act_assoc_assoc (Δ Δ' : V) {A B C : V} (f : F.Hom A B) (k : F.Hom (Δ ⊗ Δ' ⊗ B) C) :
    F.comp (F.act (Δ ⊗ Δ') f) (F.comp (F.J (α_ Δ Δ' B).hom) k) =
      F.comp (F.J (α_ Δ Δ' A).hom) (F.comp (F.act Δ (F.act Δ' f)) k) := by
  rw [← F.assoc, F.act_assoc, F.assoc]

theorem proof_act_comp_J_snd (Δ : V) {A B : V} (f : F.Hom A B) :
    F.comp (F.act Δ f) (F.J (snd Δ B)) = F.comp (F.J (snd Δ A)) f := by
  have h : ∀ X : V, snd Δ X = toUnit Δ ▷ X ≫ (λ_ X).hom := fun X =>
    (whiskerRight_toUnit_comp_leftUnitor_hom Δ X).symm
  rw [h B, F.J_comp, ← F.assoc, ← F.act_natural, F.assoc, F.act_unit, ← F.assoc, ← F.J_comp,
    ← h]

theorem proof_toIndexed_bind_assoc {Δ A B C : V} (f : F.Hom Δ A) (g : F.Hom (Δ ⊗ A) B)
    (h : F.Hom (Δ ⊗ B) C) :
    F.comp (F.J (lift (𝟙 Δ) (𝟙 Δ)))
        (F.comp (F.act Δ (F.comp (F.J (lift (𝟙 Δ) (𝟙 Δ))) (F.comp (F.act Δ f) g))) h) =
      F.comp (F.J (lift (𝟙 Δ) (𝟙 Δ))) (F.comp (F.act Δ f)
        (F.comp (F.J (lift (𝟙 (Δ ⊗ A)) (𝟙 (Δ ⊗ A))))
          (F.comp (F.act (Δ ⊗ A) g) (F.comp (F.J (fst Δ A ▷ B)) h)))) := by
  have e₁ : lift (𝟙 (Δ ⊗ A)) (𝟙 (Δ ⊗ A)) ≫ fst Δ A ▷ (Δ ⊗ A) =
      lift (𝟙 Δ) (𝟙 Δ) ▷ A ≫ (α_ Δ Δ A).hom := by ext <;> simp
  have e₂ : lift (𝟙 Δ) (𝟙 Δ) ≫ lift (𝟙 Δ) (𝟙 Δ) ▷ Δ ≫ (α_ Δ Δ Δ).hom =
      lift (𝟙 Δ) (𝟙 Δ) ≫ Δ ◁ lift (𝟙 Δ) (𝟙 Δ) := by ext <;> simp
  rw [← F.proof_act_natural_assoc (fst Δ A) g, F.proof_J_comp_comp, e₁, ← F.proof_J_comp_comp,
    ← F.proof_act_natural_assoc (lift (𝟙 Δ) (𝟙 Δ)) f, F.proof_act_assoc_assoc, F.proof_J_comp_comp,
    F.proof_J_comp_comp, Category.assoc, e₂, F.act_comp, F.act_comp, F.act_J, F.assoc, F.assoc,
    F.proof_J_comp_comp]

theorem proof_toIndexed_case_ext {Δ A B C : V} {g g' : F.Hom (Δ ⊗ (A ⊕ₒ B)) C}
    (hl : F.comp (F.J (Δ ◁ Distributive.inl A B)) g = F.comp (F.J (Δ ◁ Distributive.inl A B)) g')
    (hr : F.comp (F.J (Δ ◁ Distributive.inr A B)) g =
      F.comp (F.J (Δ ◁ Distributive.inr A B)) g') : g = g' := by
  have key : F.comp (F.J (Distributive.distlIso Δ A B).inv) g =
      F.comp (F.J (Distributive.distlIso Δ A B).inv) g' := by
    apply F.copair_ext
    · rw [F.proof_J_comp_comp, F.proof_J_comp_comp]
      simpa [Distributive.distlIso] using hl
    · rw [F.proof_J_comp_comp, F.proof_J_comp_comp]
      simpa [Distributive.distlIso] using hr
  have h := congrArg (F.comp (F.J (Distributive.distlIso Δ A B).hom)) key
  simpa only [F.proof_J_comp_comp, Iso.hom_inv_id, F.id_comp] using h

theorem proof_toIndexed_abort_ext {Δ C : V} (g g' : F.Hom (Δ ⊗ 𝟘_ V) C) : g = g' := by
  have e : snd Δ (𝟘_ V) ≫ Distributive.fromZero (Δ ⊗ 𝟘_ V) = 𝟙 _ := Distributive.abort_ext _ _
  rw [← F.id_comp g, ← F.id_comp g', ← e, ← F.proof_J_comp_comp, ← F.proof_J_comp_comp,
    F.zero_ext (F.comp (F.J (Distributive.fromZero (Δ ⊗ 𝟘_ V))) g)
      (F.comp (F.J (Distributive.fromZero (Δ ⊗ 𝟘_ V))) g')]

end Freyd

end SSA
