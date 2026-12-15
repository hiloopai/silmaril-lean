module

public import Silmaril.SSA.Krishnaswami.Cat.Model.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Cat.Model

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Cat/Model.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe v u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace Model

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

namespace Copow

variable {M : Model V} {P : M.Obj} {A : V} {X : M.Obj} (c : Copow M P A X)

/-- `cocur` commutes with reindexing. -/
theorem reidx_cocur {Γ' Γ : V} {Q : M.Obj} (u : Γ' ⟶ Γ) (g : Γ ⊗ A ⟶ M.hom P Q) :
    u ≫ c.cocur g = c.cocur (u ▷ A ≫ g) :=
  proof_reidx_cocur c u g

/-- `cocur` commutes with composition on the other side. -/
theorem cocur_comp {Γ : V} {Q Q' : M.Obj} (g : Γ ⊗ A ⟶ M.hom P Q) (h : Γ ⟶ M.hom Q Q') :
    M.comp (c.cocur g) h = c.cocur (M.comp g (fst Γ A ≫ h)) := by
  apply c.ext
  rw [c.inn_cocur, M.reidx_comp, ← M.assoc, c.inn_cocur]

/-- η. -/
theorem cocur_eta {Γ : V} {Q : M.Obj} (f : Γ ⟶ M.hom X Q) :
    c.cocur (M.comp (snd Γ A ≫ c.inn) (fst Γ A ≫ f)) = f :=
  c.ext (c.inn_cocur _)

theorem cocur_inn (Γ : V) : c.cocur (snd Γ A ≫ c.inn) = toUnit Γ ≫ M.id X := by
  apply c.ext
  rw [c.inn_cocur, comp_toUnit_assoc, M.comp_id]

/-- A coproduct of copowers is a copower by the sum (proofs.md §8.4(a)). -/
def sum {A₁ A₂ : V} {X₁ X₂ : M.Obj} (c₁ : Copow M P A₁ X₁) (c₂ : Copow M P A₂ X₂) :
    Copow M P (A₁ ⊕ₒ A₂) (M.coprod X₁ X₂) where
  inn := Distributive.desc (M.comp c₁.inn (toUnit _ ≫ M.cinl X₁ X₂))
    (M.comp c₂.inn (toUnit _ ≫ M.cinr X₁ X₂))
  cocur {Γ} _ g := M.copair (c₁.cocur (Γ ◁ Distributive.inl A₁ A₂ ≫ g))
    (c₂.cocur (Γ ◁ Distributive.inr A₁ A₂ ≫ g))
  inn_cocur g := by exact proof_sum_inn_cocur c₁ c₂ g
  ext h := by exact proof_sum_ext c₁ c₂ h

theorem sum_cocur {A₁ A₂ : V} {X₁ X₂ : M.Obj} (c₁ : Copow M P A₁ X₁) (c₂ : Copow M P A₂ X₂)
    {Γ : V} {Q : M.Obj} (g : Γ ⊗ (A₁ ⊕ₒ A₂) ⟶ M.hom P Q) :
    (c₁.sum c₂).cocur g = M.copair (c₁.cocur (Γ ◁ Distributive.inl A₁ A₂ ≫ g))
      (c₂.cocur (Γ ◁ Distributive.inr A₁ A₂ ≫ g)) := rfl

/-- The coevaluation of a sum of copowers, on the left summand. -/
theorem inl_sum_inn {A₁ A₂ : V} {X₁ X₂ : M.Obj} (c₁ : Copow M P A₁ X₁) (c₂ : Copow M P A₂ X₂) :
    Distributive.inl A₁ A₂ ≫ (c₁.sum c₂).inn = M.comp c₁.inn (toUnit _ ≫ M.cinl X₁ X₂) :=
  Distributive.inl_desc _ _

theorem inr_sum_inn {A₁ A₂ : V} {X₁ X₂ : M.Obj} (c₁ : Copow M P A₁ X₁) (c₂ : Copow M P A₂ X₂) :
    Distributive.inr A₁ A₂ ≫ (c₁.sum c₂).inn = M.comp c₂.inn (toUnit _ ≫ M.cinr X₁ X₂) :=
  Distributive.inr_desc _ _

end Copow

/-! ## Derived laws of the connectives -/

section laws

variable (M : Model V)

theorem comp_inn_cocur {Γ' Γ A : V} {P Q : M.Obj} (u : Γ' ⟶ Γ) (v : Γ' ⟶ A)
    (g : Γ ⊗ A ⟶ M.hom P Q) : M.comp (v ≫ M.inn A P) (u ≫ M.cocur g) = lift u v ≫ g :=
  (Copow.free M P A).comp_inn_cocur u v g

theorem reidx_cocur {Γ' Γ A : V} {P Q : M.Obj} (u : Γ' ⟶ Γ) (g : Γ ⊗ A ⟶ M.hom P Q) :
    u ≫ M.cocur g = M.cocur (u ▷ A ≫ g) :=
  (Copow.free M P A).reidx_cocur u g

theorem cocur_comp {Γ A : V} {P Q Q' : M.Obj} (g : Γ ⊗ A ⟶ M.hom P Q) (h : Γ ⟶ M.hom Q Q') :
    M.comp (M.cocur g) h = M.cocur (M.comp g (fst Γ A ≫ h)) :=
  (Copow.free M P A).cocur_comp g h

theorem cocur_eta {Γ A : V} {P Q : M.Obj} (f : Γ ⟶ M.hom (M.cop A P) Q) :
    M.cocur (M.comp (snd Γ A ≫ M.inn A P) (fst Γ A ≫ f)) = f :=
  (Copow.free M P A).cocur_eta f

theorem cocur_inn (Γ A : V) (P : M.Obj) :
    M.cocur (snd Γ A ≫ M.inn A P) = toUnit Γ ≫ M.id (M.cop A P) :=
  (Copow.free M P A).cocur_inn Γ

theorem comp_cur_ev {Γ' Γ A : V} {P Q : M.Obj} (u : Γ' ⟶ Γ) (v : Γ' ⟶ A)
    (g : Γ ⊗ A ⟶ M.hom P Q) : M.comp (u ≫ M.cur g) (v ≫ M.ev A Q) = lift u v ≫ g :=
  M.dual.comp_inn_cocur u v g

theorem reidx_cur {Γ' Γ A : V} {P Q : M.Obj} (u : Γ' ⟶ Γ) (g : Γ ⊗ A ⟶ M.hom P Q) :
    u ≫ M.cur g = M.cur (u ▷ A ≫ g) :=
  M.dual.reidx_cocur u g

theorem comp_cur {Γ A : V} {P' P Q : M.Obj} (h : Γ ⟶ M.hom P' P) (g : Γ ⊗ A ⟶ M.hom P Q) :
    M.comp h (M.cur g) = M.cur (M.comp (fst Γ A ≫ h) g) :=
  M.dual.cocur_comp g h

theorem cur_eta {Γ A : V} {P Q : M.Obj} (f : Γ ⟶ M.hom P (M.pow A Q)) :
    M.cur (M.comp (fst Γ A ≫ f) (snd Γ A ≫ M.ev A Q)) = f :=
  M.dual.cocur_eta f

theorem cur_snd_ev (Γ A : V) (Q : M.Obj) :
    M.cur (snd Γ A ≫ M.ev A Q) = toUnit Γ ≫ M.id (M.pow A Q) :=
  M.dual.cocur_inn Γ A Q

/-- β for copowers, in the form used by the semantics. -/
theorem inn_cocur' {Γ A : V} {P Q : M.Obj} (v : Γ ⟶ A) (g : Γ ⊗ A ⟶ M.hom P Q) :
    M.comp (v ≫ M.inn A P) (M.cocur g) = lift (𝟙 Γ) v ≫ g := by
  simpa using M.comp_inn_cocur (𝟙 Γ) v g

/-- β for powers, in the form used by the semantics. -/
theorem cur_ev' {Γ A : V} {P Q : M.Obj} (v : Γ ⟶ A) (g : Γ ⊗ A ⟶ M.hom P Q) :
    M.comp (M.cur g) (v ≫ M.ev A Q) = lift (𝟙 Γ) v ≫ g :=
  M.dual.inn_cocur' v g

/-- Composition with a map that ignores the last variable commutes with case analysis on it. -/
theorem comp_case {Γ A B : V} {P Q Q' : M.Obj} (h : Γ ⟶ M.hom P Q) (g₁ : Γ ⊗ A ⟶ M.hom Q Q')
    (g₂ : Γ ⊗ B ⟶ M.hom Q Q') :
    Distributive.case (M.comp (fst Γ A ≫ h) g₁) (M.comp (fst Γ B ≫ h) g₂) =
      M.comp (fst Γ (A ⊕ₒ B) ≫ h) (Distributive.case g₁ g₂) := by
  apply Distributive.case_ext <;> simp [M.reidx_comp]

theorem case_comp {Γ A B : V} {P Q Q' : M.Obj} (g₁ : Γ ⊗ A ⟶ M.hom P Q) (g₂ : Γ ⊗ B ⟶ M.hom P Q)
    (h : Γ ⟶ M.hom Q Q') :
    Distributive.case (M.comp g₁ (fst Γ A ≫ h)) (M.comp g₂ (fst Γ B ≫ h)) =
      M.comp (Distributive.case g₁ g₂) (fst Γ (A ⊕ₒ B) ≫ h) :=
  M.dual.comp_case h g₁ g₂

/-- β for coproducts, reindexed. -/
theorem comp_inl_copair {Γ' Γ : V} {P₁ P₂ Q : M.Obj} (u : Γ' ⟶ Γ) (g₁ : Γ ⟶ M.hom P₁ Q)
    (g₂ : Γ ⟶ M.hom P₂ Q) :
    M.comp (toUnit Γ' ≫ M.cinl P₁ P₂) (u ≫ M.copair g₁ g₂) = u ≫ g₁ := by
  have h := congrArg (fun k => u ≫ k) (M.inl_copair g₁ g₂)
  simpa only [M.reidx_comp, comp_toUnit_assoc] using h

theorem comp_inr_copair {Γ' Γ : V} {P₁ P₂ Q : M.Obj} (u : Γ' ⟶ Γ) (g₁ : Γ ⟶ M.hom P₁ Q)
    (g₂ : Γ ⟶ M.hom P₂ Q) :
    M.comp (toUnit Γ' ≫ M.cinr P₁ P₂) (u ≫ M.copair g₁ g₂) = u ≫ g₂ := by
  have h := congrArg (fun k => u ≫ k) (M.inr_copair g₁ g₂)
  simpa only [M.reidx_comp, comp_toUnit_assoc] using h

theorem comp_inl_copair_assoc {Γ' Γ : V} {P₁ P₂ Q Q' : M.Obj} (u : Γ' ⟶ Γ)
    (g₁ : Γ ⟶ M.hom P₁ Q) (g₂ : Γ ⟶ M.hom P₂ Q) (h : Γ' ⟶ M.hom Q Q') :
    M.comp (toUnit Γ' ≫ M.cinl P₁ P₂) (M.comp (u ≫ M.copair g₁ g₂) h) = M.comp (u ≫ g₁) h := by
  rw [← M.assoc, M.comp_inl_copair]

theorem comp_inr_copair_assoc {Γ' Γ : V} {P₁ P₂ Q Q' : M.Obj} (u : Γ' ⟶ Γ)
    (g₁ : Γ ⟶ M.hom P₁ Q) (g₂ : Γ ⟶ M.hom P₂ Q) (h : Γ' ⟶ M.hom Q Q') :
    M.comp (toUnit Γ' ≫ M.cinr P₁ P₂) (M.comp (u ≫ M.copair g₁ g₂) h) = M.comp (u ≫ g₂) h := by
  rw [← M.assoc, M.comp_inr_copair]

theorem reidx_copair {Γ' Γ : V} {P₁ P₂ Q : M.Obj} (u : Γ' ⟶ Γ) (g₁ : Γ ⟶ M.hom P₁ Q)
    (g₂ : Γ ⟶ M.hom P₂ Q) : u ≫ M.copair g₁ g₂ = M.copair (u ≫ g₁) (u ≫ g₂) := by
  apply M.copair_ext
  · rw [M.comp_inl_copair, M.inl_copair]
  · rw [M.comp_inr_copair, M.inr_copair]

theorem copair_comp {Γ : V} {P₁ P₂ Q Q' : M.Obj} (g₁ : Γ ⟶ M.hom P₁ Q) (g₂ : Γ ⟶ M.hom P₂ Q)
    (h : Γ ⟶ M.hom Q Q') : M.comp (M.copair g₁ g₂) h = M.copair (M.comp g₁ h) (M.comp g₂ h) := by
  apply M.copair_ext
  · rw [← M.assoc, M.inl_copair, M.inl_copair]
  · rw [← M.assoc, M.inr_copair, M.inr_copair]

theorem copair_eta {Γ : V} {P₁ P₂ Q : M.Obj} (g : Γ ⟶ M.hom (M.coprod P₁ P₂) Q) :
    M.copair (M.comp (toUnit Γ ≫ M.cinl P₁ P₂) g) (M.comp (toUnit Γ ≫ M.cinr P₁ P₂) g) = g :=
  M.copair_ext (M.inl_copair _ _) (M.inr_copair _ _)

theorem comp_pair_fst {Γ' Γ : V} {P Q₁ Q₂ : M.Obj} (u : Γ' ⟶ Γ) (f₁ : Γ ⟶ M.hom P Q₁)
    (f₂ : Γ ⟶ M.hom P Q₂) :
    M.comp (u ≫ M.pair f₁ f₂) (toUnit Γ' ≫ M.pfst Q₁ Q₂) = u ≫ f₁ :=
  M.dual.comp_inl_copair u f₁ f₂

theorem comp_pair_snd {Γ' Γ : V} {P Q₁ Q₂ : M.Obj} (u : Γ' ⟶ Γ) (f₁ : Γ ⟶ M.hom P Q₁)
    (f₂ : Γ ⟶ M.hom P Q₂) :
    M.comp (u ≫ M.pair f₁ f₂) (toUnit Γ' ≫ M.psnd Q₁ Q₂) = u ≫ f₂ :=
  M.dual.comp_inr_copair u f₁ f₂

theorem reidx_pair {Γ' Γ : V} {P Q₁ Q₂ : M.Obj} (u : Γ' ⟶ Γ) (f₁ : Γ ⟶ M.hom P Q₁)
    (f₂ : Γ ⟶ M.hom P Q₂) : u ≫ M.pair f₁ f₂ = M.pair (u ≫ f₁) (u ≫ f₂) :=
  M.dual.reidx_copair u f₁ f₂

theorem comp_pair {Γ : V} {P' P Q₁ Q₂ : M.Obj} (h : Γ ⟶ M.hom P' P) (f₁ : Γ ⟶ M.hom P Q₁)
    (f₂ : Γ ⟶ M.hom P Q₂) : M.comp h (M.pair f₁ f₂) = M.pair (M.comp h f₁) (M.comp h f₂) :=
  M.dual.copair_comp f₁ f₂ h

theorem pair_eta {Γ : V} {P Q₁ Q₂ : M.Obj} (f : Γ ⟶ M.hom P (M.prod Q₁ Q₂)) :
    M.pair (M.comp f (toUnit Γ ≫ M.pfst Q₁ Q₂)) (M.comp f (toUnit Γ ≫ M.psnd Q₁ Q₂)) = f :=
  M.dual.copair_eta f

end laws

/-! ## The indexed Freyd category of a model (proofs.md §8.2) -/

/-- `K_d`: computations of type `A` in context `Δ` are maps from `I` to `A · I` in context `Δ`.
It satisfies (R) and (F1)–(F4). -/
@[reducible]
def Kd (M : Model V) : IndexedFreyd.{v} V where
  Hom Δ A := Δ ⟶ M.hom M.I (M.cop A M.I)
  reidx u f := u ≫ f
  pure v := v ≫ M.inn _ M.I
  bind f g := M.comp f (M.cocur g)
  case g₁ g₂ := Distributive.case g₁ g₂
  abort := Distributive.abort
  reidx_id f := Category.id_comp f
  reidx_comp u' u f := Category.assoc u' u f
  reidx_pure u v := (Category.assoc u v _).symm
  pure_bind {Δ A B} v g := by
    simpa using M.comp_inn_cocur (𝟙 Δ) v g
  bind_pure {Δ A} f := by
    rw [M.cocur_inn, M.comp_id]
  bind_assoc {Δ A B C} f g h := by
    rw [M.assoc, M.cocur_comp, M.reidx_cocur]
  reidx_bind {Δ' Δ A B} u f g := by
    rw [M.reidx_comp, M.reidx_cocur]
  inl_case g₁ g₂ := Distributive.inl_case g₁ g₂
  inr_case g₁ g₂ := Distributive.inr_case g₁ g₂
  case_ext hl hr := Distributive.case_ext hl hr
  abort_ext g g' := Distributive.abort_ext g g'

/-- `K_l`: computations of type `A` in context `Δ` are maps from `A ⋔ R` to `R` in context `Δ`.
It is `K_d` of the dual model. -/
abbrev Kl (M : Model V) : IndexedFreyd.{v} V := M.dual.Kd

end Model

end SSA
