module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.Defs

/-! # Proofs: the native LetCase syntactic category -/

public section

namespace Silmaril.Isotope.LetCase.Syntactic.SyntacticProofs

open Silmaril.Isotope.LetCase.LocallyNameless

variable {τ Φ ε : Type} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε] (pe : ε)

local notation "Γ₀" => (Ctx.nil : Ctx Empty τ)

/-- Abort sequencing is closed under typed substitution. -/
theorem abortSequence_bsubst {n m : Nat} {β : BoundCtx τ n} {β' : BoundCtx τ m}
    {a b : Tm Empty Φ n} {A : τ} {σ : Fin n → Tm Empty Φ m}
    (s : TypedSubst (Γ := Γ₀) β β' σ) (h : AbortSequence Γ₀ β a b A) :
    AbortSequence Γ₀ β' (Tm.bsubst σ a) (Tm.bsubst σ b) A := by
  cases h with
  | sequence ha => exact .sequence (ha.bsubst s)
  | unsequence ha => exact .unsequence (ha.bsubst s)

theorem theory_substClosed {R : TypedRelation Empty Φ τ} (hR : SubstClosed pe R) :
    SubstClosed pe (theory R) :=
  fun s h => h.elim (fun r => Or.inl (hR s r)) (fun a => Or.inr (abortSequence_bsubst s.typed a))

theorem abortSequence_substClosed : SubstClosed pe (AbortSequence (Φ := Φ) Γ₀) :=
  fun s h => abortSequence_bsubst s.typed h

/-- Refinement over a substitution-closed theory is closed under renaming. -/
theorem refinement_rename {Q : TypedRelation Empty Φ τ} (hQ : SubstClosed pe Q)
    {n m : Nat} {β : BoundCtx τ n} {δ : BoundCtx τ m} {a b : Tm Empty Φ n} {A : τ}
    (h : Refinement pe Γ₀ Q β a b A) (ρ : BoundCtx.Renaming β δ) :
    Refinement pe Γ₀ Q δ (Tm.rename ρ.toFun a) (Tm.rename ρ.toFun b) A := by
  have s : PureTypedSubst pe Γ₀ β δ (fun i => (Tm.bv (ρ.toFun i) : Tm Empty Φ m)) :=
    ⟨fun i => by rw [← ρ.typed i]; exact .bv, fun _ => .bv⟩
  simpa only [Tm.bsubst_bv_eq_rename] using Refinement.bsubst hQ h s

/-- Opening the inserted binder at the retained variable recovers the body. -/
theorem instantiate_underBinder_bv (g : Tm Empty Φ 1) :
    Tm.instantiate (Tm.underBinder g) (.bv 0) = g := by
  rw [Tm.instantiate, Tm.underBinder, Tm.bsubst_rename]
  conv_rhs => rw [← Tm.bsubst_id g]
  apply Tm.bsubst_congr
  intro i
  refine Fin.cases rfl (fun j => j.elim0) i

/-- Two one-variable renamings agree when they agree on the variable. -/
theorem rename_one {m : Nat} (σ σ' : Fin 1 → Fin m) (h : σ 0 = σ' 0) (t : Tm Empty Φ 1) :
    Tm.rename σ t = Tm.rename σ' t :=
  Tm.rename_congr (fun i => Fin.cases h (fun j => j.elim0) i) t

/-- Inserting a binder under the composite body agrees with doing so twice. -/
theorem underBinder_comp (g h : Tm Empty Φ 1) :
    Tm.underBinder (Tm.let₁ g (Tm.underBinder h)) =
      Tm.let₁ (Tm.underBinder g) (Tm.underBinder (Tm.underBinder h)) := by
  change Tm.let₁ _ (Tm.rename _ (Tm.rename _ h)) = Tm.let₁ _ (Tm.rename _ (Tm.rename _ h))
  rw [Tm.rename_comp, Tm.rename_comp]
  refine congrArg _ (rename_one _ _ ?_ h)
  rfl

/-- Composition respects refinement over a substitution-closed theory. -/
theorem comp_congr {Q : TypedRelation Empty Φ τ} (hQ : SubstClosed pe Q) {X Y Z : τ}
    {f f' : Tm Empty Φ 1} {g g' : Tm Empty Φ 1}
    (hf : Refinement pe Γ₀ Q (.snoc .nil X) f f' Y) (hg : Refinement pe Γ₀ Q (.snoc .nil Y) g g' Z) :
    Refinement pe Γ₀ Q (.snoc .nil X) (.let₁ f (Tm.underBinder g)) (.let₁ f' (Tm.underBinder g')) Z :=
  .let₁ hf (refinement_rename pe hQ hg (BoundCtx.Renaming.underBinder .nil X Y))

theorem comp_id {X Y : τ} {f : Tm Empty Φ 1} (hf : HasType Φ Γ₀ (.snoc .nil X) f Y) :
    AbortEquiv pe Γ₀ (.snoc .nil X) (.let₁ f (Tm.underBinder (.bv 0))) f Y :=
  .equiv (.ax (.structural (.letEta f)) (.let₁ hf .bv) hf)

theorem id_comp {X Y : τ} {g : Tm Empty Φ 1} (hg : HasType Φ Γ₀ (.snoc .nil X) g Y) :
    AbortEquiv pe Γ₀ (.snoc .nil X) (.let₁ (.bv 0) (Tm.underBinder g)) g Y := by
  have e : Equiv pe Γ₀ (.snoc .nil X) (.let₁ (.bv 0) (Tm.underBinder g))
      (Tm.instantiate (Tm.underBinder g) (.bv 0)) Y :=
    .ax (.structural (.letBeta .bv)) (.let₁ .bv (HasType.underBinder hg))
      (HasType.instantiate (HasType.underBinder hg) .bv)
  rw [instantiate_underBinder_bv] at e
  exact .equiv e

theorem assoc {W X Y Z : τ} {f g h : Tm Empty Φ 1}
    (hf : HasType Φ Γ₀ (.snoc .nil W) f X) (hg : HasType Φ Γ₀ (.snoc .nil X) g Y)
    (hh : HasType Φ Γ₀ (.snoc .nil Y) h Z) :
    AbortEquiv pe Γ₀ (.snoc .nil W)
      (.let₁ (.let₁ f (Tm.underBinder g)) (Tm.underBinder h))
      (.let₁ f (Tm.underBinder (.let₁ g (Tm.underBinder h)))) Z := by
  rw [underBinder_comp]
  exact .equiv (.ax (.sequencing (.bindLet f (Tm.underBinder g) (Tm.underBinder h)))
    (.let₁ (.let₁ hf (HasType.underBinder hg)) (HasType.underBinder hh))
    (.let₁ hf (.let₁ (HasType.underBinder hg) (HasType.underBinder (HasType.underBinder hh)))))

end Silmaril.Isotope.LetCase.Syntactic.SyntacticProofs
