module

public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Native
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Substitution

/-! # Adaptive Boolean queries replay to fixed-key trees

A let-bound pure Boolean query can be expanded into a case on the query, with
the bound answer replaced by a literal in each branch (`let_expand`). A
later query whose argument depends on the answer is then specialized under the
literal to a fixed key. Completeness for fixed-key trees transfers along such
native replays (`replay_iff`).
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.BoolProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Pure Refinement Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt validAt_of_abortEquiv)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {n : Nat}
  {Δ : BoundCtx (Ty α) n} {A : Ty α}
set_option backward.isDefEq.respectTransparency false

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
private theorem expand_open (X Y : Tm Empty Φ n) (v : Tm Empty Φ n) :
    Tm.instantiate (.case (.bv 0) X.lift.lift Y.lift.lift) v = .case v X.lift Y.lift := by
  simp only [Tm.instantiate, Tm.bsubst_case, Tm.bsubst_bv, Tm.bsubst_lift]
  rw [← Tm.instantiate, ← Tm.instantiate, open_lift, open_lift]
  rfl

/-- Shannon expansion of a let-bound pure Boolean query. -/
theorem let_expand {q : Tm Empty Φ n} {K : Tm Empty Φ (n + 1)}
    (hq : HasType Φ Γ₀ Δ q boolTy) (hp : Pure pe q) (hK : HasType Φ Γ₀ (Δ.snoc boolTy) K A) :
    AbortEquiv pe Γ₀ Δ (.let₁ q K)
      (.case q (Tm.instantiate K (lit true)).lift (Tm.instantiate K (lit false)).lift) A := by
  have hX := hK.instantiate (lit_typed (Φ := Φ) (Δ := Δ) true)
  have hY := hK.instantiate (lit_typed (Φ := Φ) (Δ := Δ) false)
  have hK' : HasType Φ Γ₀ (Δ.snoc boolTy)
      (.case (.bv 0) (Tm.instantiate K (lit true)).lift.lift
        (Tm.instantiate K (lit false)).lift.lift) A :=
    .case .bv hX.lift.lift hY.lift.lift
  have split : AbortEquiv pe Γ₀ (Δ.snoc boolTy) K
      (.case (.bv 0) (Tm.instantiate K (lit true)).lift.lift
        (Tm.instantiate K (lit false)).lift.lift) A := by
    apply bool_ext hK hK'
    intro b
    rw [expand_open]
    have := case_lit (pe := pe) b hX hY
    cases b
    · exact .equiv this.symm
    · exact .equiv this.symm
  have beta := Equiv.letBeta hp hq hK'
  rw [expand_open] at beta
  exact (Refinement.let₁ (Refinement.refl hq) split).trans (.equiv beta)

/-- Validity is transitive, through the LetIter characterization. -/
theorem validAt_trans {t u w : Tm Empty Φ n}
    {d : Derivation Φ Γ₀ Δ t A} {e : Derivation Φ Γ₀ Δ u A} {g : Derivation Φ Γ₀ Δ w A}
    (h₁ : ValidAt pe d e) (h₂ : ValidAt pe e g) : ValidAt pe d g :=
  (LetIter.Semantics.Categorical.Syntactic.abortEquiv_iff_repairedLocallySmallValidity pe
    (Morphism.CaseIter.derivation d) (Morphism.CaseIter.derivation g)).mp
    (((LetIter.Semantics.Categorical.Syntactic.abortEquiv_iff_repairedLocallySmallValidity pe
      (Morphism.CaseIter.derivation d) (Morphism.CaseIter.derivation e)).mpr h₁).trans
      ((LetIter.Semantics.Categorical.Syntactic.abortEquiv_iff_repairedLocallySmallValidity pe
        (Morphism.CaseIter.derivation e) (Morphism.CaseIter.derivation g)).mpr h₂))

/-- Fixed-key completeness transfers along native replays: terms that replay
natively to fixed-key trees are valid-equal exactly when natively equal. -/
theorem replay_iff (hps : PureSum (α := α) (Φ := Φ) pe) (hΔ : Atomic Δ) {k : Nat}
    (f : Fin k → Φ) (hf : ∀ i, IsPure pe (f i)) (htrg : ∀ i, instrTrg (τ := Ty α) (f i) = boolTy)
    (arg : (i : Fin k) → Symbol Δ (instrSrc (τ := Ty α) (f i)))
    (hkey : Function.Injective fun i =>
      (f i, encode ((Free.ofSymbol (Φ := Φ) (pe := pe) (arg i)).eval (codeEnv hΔ))))
    (T U : QTree k (NativeLeaf Φ pe Δ A)) {t u : Tm Empty Φ n}
    (d : Derivation Φ Γ₀ Δ t A) (e : Derivation Φ Γ₀ Δ u A)
    (ht : AbortEquiv pe Γ₀ Δ t (leafRaw f arg T) A)
    (hu : AbortEquiv pe Γ₀ Δ u (leafRaw f arg U) A) :
    AbortEquiv pe Γ₀ Δ t u A ↔ ValidAt pe d e := by
  refine ⟨validAt_of_abortEquiv d e, fun h => ?_⟩
  have valid : ValidAt pe (leafRawDerivation f htrg arg T) (leafRawDerivation f htrg arg U) :=
    validAt_trans (validAt_trans (validAt_of_abortEquiv _ d
      (LocallyNameless.AbortEquiv.symm ht)) h) (validAt_of_abortEquiv e _ hu)
  exact ht.trans ((leafTree_reflect hps hΔ f hf htrg arg hkey T U valid).trans
    (LocallyNameless.AbortEquiv.symm hu))

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.BoolProofs
