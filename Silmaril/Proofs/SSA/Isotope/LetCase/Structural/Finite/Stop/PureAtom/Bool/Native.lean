module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Native.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Model
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Mixed.Reflection

/-! # Native leaves reflect through the all-effectful code model

A term calling no declared-pure primitive runs identically in every
branch-oracle model at `pe` and in the code model of the all-effectful
signature. The mixed reflection there applies, and its equations transport to
`pe`.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.BoolProofs

open LocallyNameless (AbortEquiv Derivation HasType Pure Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Stop.Pure (ValidAt NoPure)
open SumProofs (orun_of_validAt eval_oracle_effectful)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}
set_option backward.isDefEq.respectTransparency false

section AllEffectful

open scoped LetSeq.StraightLine.Structural

/-- No primitive passes the all-effectful purity test. -/
theorem allTrue_pureProduct : PureProduct (α := α) (Φ := Φ) (false : Bool) :=
  fun _ hf => absurd hf (fun h => by cases h)

/-- Without declared-pure calls, an oracle run is the all-effectful code run. -/
theorem orun_eq_crun_allTrue {o : Oracle Φ} {n : Nat} {β : BoundCtx (Ty α) n}
    {t : Tm Empty Φ n} {A : Ty α} (d : Derivation Φ Γ₀ β t A) :
    NoPure pe t → ∀ ρ : BoundEnv (CVal α Φ) β, orun pe o d ρ = crun (false : Bool) d ρ := by
  induction d with
  | fv => intro _ _; rfl
  | bv => intro _ _; rfl
  | unit => intro _ _; rfl
  | op _ ih =>
    intro hn ρ
    unfold orun crun at ih ⊢
    simp only [LocallyNameless.Derivation.denote, ih hn.2 ρ]
    congr 1
    funext x
    exact (eval_oracle_effectful hn.1 x).trans
      (PureAtomProofs.eval_effectful (pe := (false : Bool)) (fun h => by cases h) x).symm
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

/-- Leaf reflection: native terms whose runs in one oracle model agree at
the canonical inputs of an atomic context are natively equal at `pe`. -/
theorem leaf_reflect {o : Oracle Φ} {n : Nat} {Δ : BoundCtx (Ty α) n} (hΔ : Atomic Δ)
    {t u : Tm Empty Φ n} {A : Ty α} (d : Derivation Φ Γ₀ Δ t A) (e : Derivation Φ Γ₀ Δ u A)
    (ht : NoPure pe t) (hu : NoPure pe u)
    (h : orun pe o d (codeEnv hΔ) = orun pe o e (codeEnv hΔ)) : AbortEquiv pe Γ₀ Δ t u A := by
  rw [orun_eq_crun_allTrue d ht, orun_eq_crun_allTrue e hu] at h
  exact Stop.Pure.abortEquiv_of_allTrue
    (MixedProofs.abortEquiv_of_crun allTrue_pureProduct hΔ d e h)

end AllEffectful

section Trees

variable {o : Oracle Φ} {n k : Nat} {Δ : BoundCtx (Ty α) n} {A : Ty α}

/-- A raw tree of native leaves runs as the leaf its query answers select. -/
theorem leafRaw_run (f : Fin k → Φ) (htrg : ∀ i, instrTrg (τ := Ty α) (f i) = boolTy)
    (arg : (i : Fin k) → Symbol Δ (instrSrc (τ := Ty α) (f i))) (ρ : BoundEnv (CVal α Φ) Δ)
    (σ : Fin k → Bool)
    (hans : ∀ i, orun pe o (queryDerivation f htrg arg i) ρ = pure (bval (σ i))) :
    (T : QTree k (NativeLeaf Φ pe Δ A)) →
      orun pe o (leafRawDerivation f htrg arg T) ρ = orun pe o (T.select σ).derivation ρ
  | .leaf _ => rfl
  | .node i l r => by
    have ihl := leafRaw_run f htrg arg ρ σ hans l
    have ihr := leafRaw_run f htrg arg ρ σ hans r
    cases hσ : σ i
    · have q : orun pe o (queryDerivation f htrg arg i) ρ = pure (Sum.inr PUnit.unit) := by
        rw [hans i, hσ]; rfl
      have hs : QTree.select σ (.node i l r) = QTree.select σ r := by simp [QTree.select, hσ]
      rw [leafRawDerivation, SumProofs.orun_case_inr _ _ q,
        orun_rename _ _ ρ _ (fun _ => HEq.rfl), ihr, hs]
    · have q : orun pe o (queryDerivation f htrg arg i) ρ = pure (Sum.inl PUnit.unit) := by
        rw [hans i, hσ]; rfl
      have hs : QTree.select σ (.node i l r) = QTree.select σ l := by simp [QTree.select, hσ]
      rw [leafRawDerivation, SumProofs.orun_case_inl _ _ q,
        orun_rename _ _ ρ _ (fun _ => HEq.rfl), ihl, hs]

omit [HasEff Φ ε] in
theorem leaf_typed_map [HasEff Φ ε] :
    (T : QTree k (NativeLeaf Φ pe Δ A)) → (T.map (fun v => v.term)).Typed Δ A
  | .leaf v => v.derivation.toHasType
  | .node _ l r => ⟨leaf_typed_map l, leaf_typed_map r⟩

/-- Raw Boolean query trees with native leaves and distinct keys, valid-equal
at `pe`, are natively equal. -/
theorem leafTree_reflect (hps : PureSum (α := α) (Φ := Φ) pe) (hΔ : Atomic Δ)
    (f : Fin k → Φ) (hf : ∀ i, IsPure pe (f i)) (htrg : ∀ i, instrTrg (τ := Ty α) (f i) = boolTy)
    (arg : (i : Fin k) → Symbol Δ (instrSrc (τ := Ty α) (f i)))
    (hkey : Function.Injective fun i =>
      (f i, encode ((Free.ofSymbol (Φ := Φ) (pe := pe) (arg i)).eval (codeEnv hΔ))))
    (T U : QTree k (NativeLeaf Φ pe Δ A))
    (h : ValidAt pe (leafRawDerivation f htrg arg T) (leafRawDerivation f htrg arg U)) :
    AbortEquiv pe Γ₀ Δ (leafRaw f arg T) (leafRaw f arg U) A := by
  refine tree_reflect (qs := queryTerm f arg) (fun i => (queryDerivation f htrg arg i).toHasType)
    (fun i => .op (hf i) (symbol_pure (arg i))) (leaf_typed_map T) (leaf_typed_map U) ?_
  intro σ
  obtain ⟨o, ho⟩ := realize _ hkey σ
  have hans : ∀ i, orun pe o (queryDerivation f htrg arg i) (codeEnv hΔ) = pure (bval (σ i)) :=
    fun i => by
      rw [query_run f hf htrg arg _ i]
      exact congrArg (fun b => pure (bval b)) (ho i)
  have runs := orun_of_validAt hps o h (codeEnv hΔ)
  rw [leafRaw_run f htrg arg _ σ hans T, leafRaw_run f htrg arg _ σ hans U] at runs
  rw [select_map, select_map]
  exact leaf_reflect hΔ _ _ (T.select σ).noPure (U.select σ).noPure runs

end Trees

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.BoolProofs
