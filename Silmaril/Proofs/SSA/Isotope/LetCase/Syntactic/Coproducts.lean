module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.Thms
public import Silmaril.SSA.Isotope.LetCase.Syntactic.Coproducts.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Syntactic

/-! # Proofs: binary coproducts in the native LetCase syntactic category -/

public section

namespace Silmaril.Isotope.LetCase.Syntactic.CoproductProofs

open Silmaril.Isotope.LetCase.LocallyNameless

variable {τ Φ ε : Type} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε] (pe : ε)

local notation "Γ₀" => (Ctx.nil : Ctx Empty τ)

/-- On a one-variable term, a substitution agreeing with a renaming on the
variable is that renaming. -/
theorem bsubst_one {m : Nat} (σ : Fin 1 → Tm Empty Φ m) (ρ : Fin 1 → Fin m)
    (h : σ 0 = .bv (ρ 0)) (f : Tm Empty Φ 1) :
    Tm.bsubst σ f = Tm.rename ρ f := by
  rw [← Tm.bsubst_bv_eq_rename]
  exact Tm.bsubst_congr (fun i => Fin.cases h (fun j => j.elim0) i) f

theorem instantiate_desc_inl (f g : Tm Empty Φ 1) :
    Tm.instantiate (Tm.underBinder (descTm f g)) (.inl (.bv 0)) =
      .case (.inl (.bv 0)) (Tm.underBinder f) (Tm.underBinder g) := by
  simp only [Tm.instantiate, Tm.underBinder, Tm.rename, Tm.bsubst]
  refine congrArg₂ _ ?_ ?_
  · rw [Tm.rename_comp, Tm.bsubst_rename]; exact bsubst_one _ _ rfl _
  · rw [Tm.rename_comp, Tm.bsubst_rename]; exact bsubst_one _ _ rfl _

theorem instantiate_desc_inr (f g : Tm Empty Φ 1) :
    Tm.instantiate (Tm.underBinder (descTm f g)) (.inr (.bv 0)) =
      .case (.inr (.bv 0)) (Tm.underBinder f) (Tm.underBinder g) := by
  simp only [Tm.instantiate, Tm.underBinder, Tm.rename, Tm.bsubst]
  refine congrArg₂ _ ?_ ?_
  · rw [Tm.rename_comp, Tm.bsubst_rename]; exact bsubst_one _ _ rfl _
  · rw [Tm.rename_comp, Tm.bsubst_rename]; exact bsubst_one _ _ rfl _

theorem inl_desc {X Y Z : τ} {f g : Tm Empty Φ 1}
    (hf : HasType Φ Γ₀ (.snoc .nil X) f Z) (hg : HasType Φ Γ₀ (.snoc .nil Y) g Z) :
    AbortEquiv pe Γ₀ (.snoc .nil X) (.let₁ (.inl (.bv 0)) (Tm.underBinder (descTm f g))) f Z := by
  have hD := descTm_hasType hf hg
  have e1 : Equiv pe Γ₀ (.snoc .nil X) (.let₁ (.inl (.bv 0)) (Tm.underBinder (descTm f g)))
      (Tm.instantiate (Tm.underBinder (descTm f g)) (.inl (.bv 0))) Z :=
    .ax (.structural (.letBeta (.inl .bv))) (.let₁ (.inl .bv) (HasType.underBinder hD))
      (HasType.instantiate (HasType.underBinder hD) (.inl .bv))
  rw [instantiate_desc_inl] at e1
  have e2 : Equiv pe Γ₀ (.snoc .nil X) (.case (.inl (.bv 0)) (Tm.underBinder f) (Tm.underBinder g))
      (.let₁ (.bv 0) (Tm.underBinder f)) Z :=
    .ax (.structural (.caseBetaL _ _ _))
      (.case (.inl (B := Y) .bv) (HasType.underBinder hf) (HasType.underBinder hg))
      (.let₁ .bv (HasType.underBinder hf))
  exact (Refinement.equiv e1).trans ((Refinement.equiv e2).trans (SyntacticProofs.id_comp pe hf))

theorem inr_desc {X Y Z : τ} {f g : Tm Empty Φ 1}
    (hf : HasType Φ Γ₀ (.snoc .nil X) f Z) (hg : HasType Φ Γ₀ (.snoc .nil Y) g Z) :
    AbortEquiv pe Γ₀ (.snoc .nil Y) (.let₁ (.inr (.bv 0)) (Tm.underBinder (descTm f g))) g Z := by
  have hD := descTm_hasType hf hg
  have e1 : Equiv pe Γ₀ (.snoc .nil Y) (.let₁ (.inr (.bv 0)) (Tm.underBinder (descTm f g)))
      (Tm.instantiate (Tm.underBinder (descTm f g)) (.inr (.bv 0))) Z :=
    .ax (.structural (.letBeta (.inr .bv))) (.let₁ (.inr .bv) (HasType.underBinder hD))
      (HasType.instantiate (HasType.underBinder hD) (.inr .bv))
  rw [instantiate_desc_inr] at e1
  have e2 : Equiv pe Γ₀ (.snoc .nil Y) (.case (.inr (.bv 0)) (Tm.underBinder f) (Tm.underBinder g))
      (.let₁ (.bv 0) (Tm.underBinder g)) Z :=
    .ax (.structural (.caseBetaR _ _ _))
      (.case (.inr (A := X) .bv) (HasType.underBinder hf) (HasType.underBinder hg))
      (.let₁ .bv (HasType.underBinder hg))
  exact (Refinement.equiv e1).trans ((Refinement.equiv e2).trans (SyntacticProofs.id_comp pe hg))

theorem desc_eta {X Y : τ} :
    AbortEquiv pe Γ₀ (.snoc .nil (coprod X Y)) (descTm (.inl (.bv 0)) (.inr (.bv 0)))
      (.bv 0 : Tm Empty Φ 1) (coprod X Y) :=
  .equiv (.ax (.structural (.caseEta (.bv 0)))
    (.case .bv (.inl .bv) (.inr .bv)) .bv)

theorem desc_comp {X Y Z W : τ} {f g h : Tm Empty Φ 1}
    (hf : HasType Φ Γ₀ (.snoc .nil X) f Z) (hg : HasType Φ Γ₀ (.snoc .nil Y) g Z)
    (hh : HasType Φ Γ₀ (.snoc .nil Z) h W) :
    AbortEquiv pe Γ₀ (.snoc .nil (coprod X Y)) (.let₁ (descTm f g) (Tm.underBinder h))
      (descTm (.let₁ f (Tm.underBinder h)) (.let₁ g (Tm.underBinder h))) W := by
  simp only [descTm, SyntacticProofs.underBinder_comp]
  exact .equiv (.ax (.sequencing (.bindLetCase _ _ _ _))
    (.let₁ (descTm_hasType hf hg) (HasType.underBinder hh))
    (.case .bv (.let₁ (HasType.underBinder hf) (HasType.underBinder (HasType.underBinder hh)))
      (.let₁ (HasType.underBinder hg) (HasType.underBinder (HasType.underBinder hh)))))

/-- Copairing respects refinement over a substitution-closed theory. -/
theorem desc_congr {Q : TypedRelation Empty Φ τ} (hQ : SubstClosed pe Q) {X Y Z : τ}
    {f f' g g' : Tm Empty Φ 1}
    (hf : Refinement pe Γ₀ Q (.snoc .nil X) f f' Z) (hg : Refinement pe Γ₀ Q (.snoc .nil Y) g g' Z) :
    Refinement pe Γ₀ Q (.snoc .nil (coprod X Y)) (descTm f g) (descTm f' g') Z :=
  .case (Refinement.refl .bv)
    (SyntacticProofs.refinement_rename pe hQ hf (BoundCtx.Renaming.underBinder .nil (coprod X Y) X))
    (SyntacticProofs.refinement_rename pe hQ hg (BoundCtx.Renaming.underBinder .nil (coprod X Y) Y))

end Silmaril.Isotope.LetCase.Syntactic.CoproductProofs
