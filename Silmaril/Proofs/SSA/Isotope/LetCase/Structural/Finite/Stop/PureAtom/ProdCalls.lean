module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ProdCalls.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Native

/-! # Reflection for product-calling terms in the sum-oracle models

Fix a signature with `PureSum pe`. A term whose declared-pure calls all have
product-generated results runs in every branch-oracle model exactly as in the
code model of the restricted purity instance. The oracle's product tags agree
with the code model's path tags at every depth. That instance satisfies the
product condition for the whole signature, so the existing mixed reflection
applies to it. Its equations transport back to `pe` because purity there
implies purity at `pe`.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ProdCallsProofs

open LocallyNameless (AbortEquiv CoreAxiom Derivation Equiv HasType Pure Refinement
  SequencingAxiom StructuralAxiom Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Stop.Pure (ValidAt)

variable {α Φ : Type} [HasTy Φ (Ty α)]
set_option backward.isDefEq.respectTransparency false

section Tags

omit [HasTy Φ (Ty α)]

/-- At product-generated types, the oracle answer is the code-model answer:
the tags agree at every depth. -/
theorem oracleTagged_prod (o : Oracle Φ) (f : Φ) :
    (T : Ty α) → ProdTy T → (tag : Code Φ → Code Φ) → (c : Code Φ) →
      oracleTagged o f T tag c = pureValue T (fun _ p => Code.app f (tag (pathTag p c)))
  | .base _, _, _, _ => rfl
  | .unit, _, _, _ => rfl
  | .product A B, h, tag, c => by
    simp only [oracleTagged, pureValue]
    rw [oracleTagged_prod o f A h.1 (fun z => tag (.inl z)) c,
      oracleTagged_prod o f B h.2 (fun z => tag (.inr z)) c]
    rfl
  | .coprod _ _, h, _, _ => h.elim
  | .empty, h, _, _ => h.elim

theorem oracleValue_prod (o : Oracle Φ) (f : Φ) {T : Ty α} (h : ProdTy T) (c : Code Φ) :
    oracleValue o f T c = pureValue T (fun _ p => Code.app f (pathTag p c)) :=
  oracleTagged_prod o f T h id c

end Tags

section Mono

variable {ε₁ ε₂ : Type} [HasEff Φ ε₁] [HasEff Φ ε₂] {p₁ : ε₁} {p₂ : ε₂}
  (hmono : ∀ f : Φ, IsPure p₁ f → IsPure p₂ f)
include hmono

omit [HasTy Φ (Ty α)] in
theorem pure_mono {n : Nat} {t : Tm Empty Φ n} (h : Pure p₁ t) : Pure p₂ t := by
  induction h with
  | fv => exact .fv
  | bv => exact .bv
  | op hf _ ih => exact .op (hmono _ hf) ih
  | let₁ _ _ iha ihb => exact .let₁ iha ihb
  | unit => exact .unit
  | pair _ _ iha ihb => exact .pair iha ihb
  | let₂ _ _ iha ihb => exact .let₂ iha ihb
  | inl _ ih => exact .inl ih
  | inr _ ih => exact .inr ih
  | case _ _ _ ihe ihl ihr => exact .case ihe ihl ihr
  | abort _ ih => exact .abort ih

omit [HasTy Φ (Ty α)] in
theorem core_mono {n : Nat} {a b : Tm Empty Φ n} (h : CoreAxiom p₁ a b) : CoreAxiom p₂ a b := by
  cases h with
  | structural h =>
    apply CoreAxiom.structural
    cases h with
    | letBeta hp => exact .letBeta (pure_mono hmono hp)
    | letEta => exact .letEta _
    | unitEta => exact .unitEta _
    | pairBeta => exact .pairBeta _ _ _
    | pairEta => exact .pairEta _
    | caseBetaL => exact .caseBetaL _ _ _
    | caseBetaR => exact .caseBetaR _ _ _
    | caseEta => exact .caseEta _
    | emptyInitial => exact .emptyInitial _ _ _
  | sequencing h =>
    apply CoreAxiom.sequencing
    cases h with
    | bindOp => exact .bindOp _ _
    | bindLet => exact .bindLet _ _ _
    | bindLetPair => exact .bindLetPair _ _ _
    | bindLetCase => exact .bindLetCase _ _ _ _
    | bindPair => exact .bindPair _ _
    | bindCase => exact .bindCase _ _ _

theorem equiv_mono {n : Nat} {β : BoundCtx (Ty α) n} {a b : Tm Empty Φ n} {A : Ty α}
    (h : Equiv p₁ Γ₀ β a b A) : Equiv p₂ Γ₀ β a b A := by
  induction h with
  | refl h => exact .refl h
  | symm _ ih => exact .symm ih
  | trans _ _ iha ihb => exact .trans iha ihb
  | op _ ih => exact .op ih
  | let₁ _ _ iha ihb => exact .let₁ iha ihb
  | unit => exact .unit
  | pair _ _ iha ihb => exact .pair iha ihb
  | let₂ _ _ iha ihb => exact .let₂ iha ihb
  | inl _ ih => exact .inl ih
  | inr _ ih => exact .inr ih
  | case _ _ _ ihe ihl ihr => exact .case ihe ihl ihr
  | abort _ ih => exact .abort ih
  | ax law ha hb => exact .ax (core_mono hmono law) ha hb

/-- Repaired equations transport along an inclusion of declared-pure
primitives. -/
theorem abortEquiv_mono {n : Nat} {β : BoundCtx (Ty α) n} {a b : Tm Empty Φ n} {A : Ty α}
    (h : AbortEquiv p₁ Γ₀ β a b A) : AbortEquiv p₂ Γ₀ β a b A := by
  induction h with
  | equiv h => exact .equiv (equiv_mono hmono h)
  | primitive law ha hb => exact .primitive law ha hb
  | trans _ _ iha ihb => exact .trans iha ihb
  | op _ ih => exact .op ih
  | let₁ _ _ iha ihb => exact .let₁ iha ihb
  | pair _ _ iha ihb => exact .pair iha ihb
  | let₂ _ _ iha ihb => exact .let₂ iha ihb
  | inl _ ih => exact .inl ih
  | inr _ ih => exact .inr ih
  | case _ _ _ ihe ihl ihr => exact .case ihe ihl ihr
  | abort _ ih => exact .abort ih

end Mono

section Restricted

variable {ε ε₂ : Type} [HasEff Φ ε] [HasEff Φ ε₂] {pe : ε} {p₂ : ε₂}
  (hres : ∀ f : Φ, IsPure p₂ f ↔ IsPure pe f ∧ ProdTy (instrTrg (τ := Ty α) f))
include hres

/-- Without declared-pure sum calls, an oracle run is the restricted code run. -/
theorem orun_eq_crun_res {o : Oracle Φ} {n : Nat} {β : BoundCtx (Ty α) n}
    {t : Tm Empty Φ n} {A : Ty α} (d : Derivation Φ Γ₀ β t A) :
    ProdCalls (α := α) pe t → ∀ ρ : BoundEnv (CVal α Φ) β, orun pe o d ρ = crun p₂ d ρ := by
  induction d with
  | fv => intro _ _; rfl
  | bv => intro _ _; rfl
  | unit => intro _ _; rfl
  | @op _ _ f _ _ ih =>
    intro hn ρ
    unfold orun crun at ih ⊢
    simp only [LocallyNameless.Derivation.denote, ih hn.2 ρ]
    congr 1
    funext x
    by_cases hf : IsPure pe f
    · have hT := hn.1 hf
      obtain ⟨V, hV, _⟩ := PureAtomProofs.pureValue_some _ hT
        (fun _ p => Code.app f (pathTag p (encode x)))
      have code := PureAtomProofs.eval_pure_of (pe := p₂) ((hres f).mpr ⟨hf, hT⟩) x hV
      have oracle := SumProofs.eval_oracle (o := o) hf x ((oracleValue_prod o f hT _).trans hV)
      exact oracle.trans code.symm
    · have hf₂ : ¬ IsPure p₂ f := fun h => hf ((hres f).mp h).1
      exact (SumProofs.eval_oracle_effectful hf x).trans
        (PureAtomProofs.eval_effectful hf₂ x).symm
  | let₁ _ _ iha ihb =>
    intro hn ρ
    unfold orun crun at iha ihb ⊢
    simp only [LocallyNameless.Derivation.denote, iha hn.1 ρ]
    congr 1
    funext x
    exact ihb hn.2 _
  | pair _ _ iha ihb =>
    intro hn ρ
    unfold orun crun at iha ihb ⊢
    simp only [LocallyNameless.Derivation.denote, iha hn.1 ρ, ihb hn.2 ρ]
  | let₂ _ _ iha ihb =>
    intro hn ρ
    unfold orun crun at iha ihb ⊢
    simp only [LocallyNameless.Derivation.denote, iha hn.1 ρ]
    congr 1
    funext x
    exact ihb hn.2 _
  | inl _ ih | inr _ ih | abort _ ih =>
    intro hn ρ
    unfold orun crun at ih ⊢
    simp only [LocallyNameless.Derivation.denote, ih hn ρ]
  | case _ _ _ ihe ihl ihr =>
    intro hn ρ
    unfold orun crun at ihe ihl ihr ⊢
    simp only [LocallyNameless.Derivation.denote, ihe hn.1 ρ]
    congr 1
    funext v
    split
    · exact ihl hn.2.1 _
    · exact ihr hn.2.2 _

/-- Leaf reflection through a restricted instance. -/
theorem leaf_reflect_res {o : Oracle Φ} {n : Nat} {Δ : BoundCtx (Ty α) n} (hΔ : Atomic Δ)
    {t u : Tm Empty Φ n} {A : Ty α} (d : Derivation Φ Γ₀ Δ t A) (e : Derivation Φ Γ₀ Δ u A)
    (ht : ProdCalls (α := α) pe t) (hu : ProdCalls (α := α) pe u)
    (h : orun pe o d (codeEnv hΔ) = orun pe o e (codeEnv hΔ)) : AbortEquiv pe Γ₀ Δ t u A := by
  rw [orun_eq_crun_res hres d ht, orun_eq_crun_res hres e hu] at h
  exact abortEquiv_mono (fun f hf => ((hres f).mp hf).1)
    (MixedProofs.abortEquiv_of_crun (fun f hf => ((hres f).mp hf).2) hΔ d e h)

end Restricted

section Leaves

variable {ε : Type} [HasEff Φ ε] {pe : ε}

/-- The restricted instance declares pure exactly the product-result pure
primitives. -/
theorem restrict_isPure (f : Φ) :
    @IsPure Φ RTag (restrictEff (α := α) pe) RTag.pure f ↔
      IsPure pe f ∧ ProdTy (instrTrg (τ := Ty α) f) := by
  classical
  change (if IsPure pe f ∧ ProdTy (instrTrg (τ := Ty α) f) then RTag.pure else RTag.eff) =
    RTag.pure ↔ _
  split
  · next h => exact ⟨fun _ => h, fun _ => rfl⟩
  · next h => exact ⟨(fun e => by cases e), fun e => absurd e h⟩

/-- Product-calling terms whose runs agree in one oracle model, at the
canonical inputs of an atomic context, are natively equal at `pe`. -/
theorem prod_leaf_reflect {o : Oracle Φ} {n : Nat} {Δ : BoundCtx (Ty α) n} (hΔ : Atomic Δ)
    {t u : Tm Empty Φ n} {A : Ty α} (d : Derivation Φ Γ₀ Δ t A) (e : Derivation Φ Γ₀ Δ u A)
    (ht : ProdCalls (α := α) pe t) (hu : ProdCalls (α := α) pe u)
    (h : orun pe o d (codeEnv hΔ) = orun pe o e (codeEnv hΔ)) : AbortEquiv pe Γ₀ Δ t u A :=
  letI : HasEff Φ RTag := restrictEff (α := α) pe
  leaf_reflect_res (p₂ := RTag.pure) restrict_isPure hΔ d e ht hu h

end Leaves

section Trees

open _root_.Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool
open Bool.BoolProofs (realize query_run bval tree_reflect symbol_pure orun_rename select_map)

variable {ε : Type} [HasEff Φ ε] {pe : ε} {o : Oracle Φ} {n k : Nat}
  {Δ : BoundCtx (Ty α) n} {A : Ty α}

/-- A raw tree of product-calling leaves runs as its selected leaf. -/
theorem prodRaw_run (f : Fin k → Φ) (htrg : ∀ i, instrTrg (τ := Ty α) (f i) = boolTy)
    (arg : (i : Fin k) → Symbol Δ (instrSrc (τ := Ty α) (f i))) (ρ : BoundEnv (CVal α Φ) Δ)
    (σ : Fin k → Bool)
    (hans : ∀ i, orun pe o (queryDerivation f htrg arg i) ρ = pure (bval (σ i))) :
    (T : QTree k (ProdLeaf Φ pe Δ A)) →
      orun pe o (prodRawDerivation f htrg arg T) ρ = orun pe o (T.select σ).derivation ρ
  | .leaf _ => rfl
  | .node i l r => by
    have ihl := prodRaw_run f htrg arg ρ σ hans l
    have ihr := prodRaw_run f htrg arg ρ σ hans r
    cases hσ : σ i
    · have q : orun pe o (queryDerivation f htrg arg i) ρ = pure (Sum.inr PUnit.unit) := by
        rw [hans i, hσ]; rfl
      have hs : QTree.select σ (.node i l r) = QTree.select σ r := by simp [QTree.select, hσ]
      rw [prodRawDerivation, SumProofs.orun_case_inr _ _ q,
        orun_rename _ _ ρ _ (fun _ => HEq.rfl), ihr, hs]
    · have q : orun pe o (queryDerivation f htrg arg i) ρ = pure (Sum.inl PUnit.unit) := by
        rw [hans i, hσ]; rfl
      have hs : QTree.select σ (.node i l r) = QTree.select σ l := by simp [QTree.select, hσ]
      rw [prodRawDerivation, SumProofs.orun_case_inl _ _ q,
        orun_rename _ _ ρ _ (fun _ => HEq.rfl), ihl, hs]

omit [HasEff Φ ε] in
theorem prod_typed_map [HasEff Φ ε] :
    (T : QTree k (ProdLeaf Φ pe Δ A)) → (T.map (fun v => v.term)).Typed Δ A
  | .leaf v => v.derivation.toHasType
  | .node _ l r => ⟨prod_typed_map l, prod_typed_map r⟩

/-- Raw Boolean query trees with product-calling leaves and distinct keys,
valid-equal at `pe`, are natively equal. -/
theorem prodTree_reflect (hps : PureSum (α := α) (Φ := Φ) pe) (hΔ : Atomic Δ)
    (f : Fin k → Φ) (hf : ∀ i, IsPure pe (f i)) (htrg : ∀ i, instrTrg (τ := Ty α) (f i) = boolTy)
    (arg : (i : Fin k) → Symbol Δ (instrSrc (τ := Ty α) (f i)))
    (hkey : Function.Injective fun i =>
      (f i, encode ((Free.ofSymbol (Φ := Φ) (pe := pe) (arg i)).eval (codeEnv hΔ))))
    (T U : QTree k (ProdLeaf Φ pe Δ A))
    (h : ValidAt pe (prodRawDerivation f htrg arg T) (prodRawDerivation f htrg arg U)) :
    AbortEquiv pe Γ₀ Δ (prodRaw f arg T) (prodRaw f arg U) A := by
  refine tree_reflect (qs := queryTerm f arg) (fun i => (queryDerivation f htrg arg i).toHasType)
    (fun i => .op (hf i) (symbol_pure (arg i))) (prod_typed_map T) (prod_typed_map U) ?_
  intro σ
  obtain ⟨o, ho⟩ := realize _ hkey σ
  have hans : ∀ i, orun pe o (queryDerivation f htrg arg i) (codeEnv hΔ) = pure (bval (σ i)) :=
    fun i => by
      rw [query_run f hf htrg arg _ i]
      exact congrArg (fun b => pure (bval b)) (ho i)
  have runs := SumProofs.orun_of_validAt hps o h (codeEnv hΔ)
  rw [prodRaw_run f htrg arg _ σ hans T, prodRaw_run f htrg arg _ σ hans U] at runs
  rw [select_map, select_map]
  exact prod_leaf_reflect hΔ _ _ (T.select σ).prodCalls (U.select σ).prodCalls runs

end Trees

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ProdCallsProofs
