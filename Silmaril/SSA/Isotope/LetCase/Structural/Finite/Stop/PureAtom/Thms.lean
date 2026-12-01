module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.Pure.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom

/-! # Declared-pure primitives with atom results

Fix any effect type, `HasEff Φ ε` and purity test `pe`, and suppose every
declared-pure primitive returns an atom (`PureAtomic pe`). Validity is the
unchanged `Stop.Pure.ValidAt pe`. The free context is empty and the bound
context is atomic.

- Native replay (`normal_form`): every pure term equals, by the historic
  equations `Equiv pe`, the readback of a symbolic value `Free`. Pure calls
  become application nodes and every structural redex is reduced; duplicated
  and discarded pure calls are handled by `letBeta`.
- The code model lies in the class (`crun_of_validAt`). It answers a
  declared-pure call with the code `Code.app f (encode x)`, not as a request:
  a symbolic value runs to `pure` of its code (`crun_free`). At the canonical
  input environment the code determines the symbolic value (`eval_injective`).
- Separation (`validAt_free_iff`): two symbolic values are valid-equal exactly
  when they are equal. Hence validity and `Equiv pe` agree on pure terms
  (`equiv_iff_validAt`, `abortEquiv_iff_validAt`).
- Pure results are observed by effectful consumers: an effectful request
  applied to two pure arguments is valid-equal exactly when the arguments are
  natively equal (`validAt_request_iff`).

Not covered: terms that mix effectful requests with later pure computation in
general, non-atomic bound contexts, and declared-pure results other than
atoms. Declared-pure unit results are handled separately in `Stop.Pure`.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom

open LocallyNameless (AbortEquiv Derivation Equiv Pure Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Stop.Pure (ValidAt validAt_of_abortEquiv)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}
  {n : Nat} {Δ : BoundCtx (Ty α) n} {A : Ty α}

/-- Symbolic values are pure terms. -/
theorem free_pure (v : Free Φ pe Δ A) : Pure pe v.term :=
  PureAtomProofs.free_pure v

/-- Every pure term at an atomic context natively equals a symbolic value. -/
theorem normal_form (hpa : PureAtomic (α := α) (Φ := Φ) pe) (hΔ : Atomic Δ) {t : Tm Empty Φ n}
    (d : Derivation Φ Γ₀ Δ t A) (hp : Pure pe t) :
    ∃ v : Free Φ pe Δ A, Equiv pe Γ₀ Δ t v.term A :=
  PureAtomProofs.normal_form (SplitProofs.pureProduct_of_atomic hpa) hΔ d hp

/-- A declared-pure call with an atom result answers with its code. -/
theorem eval_pure {f : Φ} (hf : IsPure pe f) {a : α} (h : instrTrg (τ := Ty α) f = .base a)
    (x : CVal α Φ (instrSrc (τ := Ty α) f)) :
    (codeModel pe).eval f x = pure (cast (congrArg (CVal α Φ) h.symm) (Code.app f (encode x))) :=
  PureAtomProofs.eval_pure hf h x

/-- Every other call is a pending request. -/
theorem eval_effectful {f : Φ} (hf : ¬ IsPure pe f) (x : CVal α Φ (instrSrc (τ := Ty α) f)) :
    (codeModel pe).eval f x = pending f x :=
  PureAtomProofs.eval_effectful hf x

/-- Symbolic values run purely: declared-pure calls are neither pending nor logged. -/
theorem crun_free (v : Free Φ pe Δ A) (ρ : BoundEnv (CVal α Φ) Δ) :
    crun pe v.derivation ρ = pure (v.eval ρ) :=
  PureAtomProofs.crun_free v ρ

/-- At the canonical input environment, a symbolic value is determined by its code. -/
theorem eval_injective (hΔ : Atomic Δ) :
    Function.Injective (Free.eval (pe := pe) (codeEnv (Φ := Φ) hΔ) : Free Φ pe Δ A → CVal α Φ A) :=
  PureAtomProofs.eval_injective hΔ

/-- The code model lies in the repaired class at purity test `pe`. -/
theorem crun_of_validAt (hpa : PureAtomic (α := α) (Φ := Φ) pe) {m : Nat}
    {β : BoundCtx (Ty α) m} {t u : Tm Empty Φ m}
    {d : Derivation Φ Γ₀ β t A} {e : Derivation Φ Γ₀ β u A}
    (h : ValidAt pe d e) (ρ : BoundEnv (CVal α Φ) β) : crun pe d ρ = crun pe e ρ :=
  PureAtomProofs.crun_of_validAt (SplitProofs.pureProduct_of_atomic hpa) h ρ

/-- Distinct symbolic values are separated. -/
theorem validAt_free_iff (hpa : PureAtomic (α := α) (Φ := Φ) pe) (hΔ : Atomic Δ)
    (v w : Free Φ pe Δ A) : ValidAt pe v.derivation w.derivation ↔ v = w :=
  PureAtomProofs.validAt_free_iff (SplitProofs.pureProduct_of_atomic hpa) hΔ v w

/-- On pure terms at an atomic context, validity is the historic native equality. -/
theorem equiv_iff_validAt (hpa : PureAtomic (α := α) (Φ := Φ) pe) (hΔ : Atomic Δ)
    {t u : Tm Empty Φ n} (d : Derivation Φ Γ₀ Δ t A) (e : Derivation Φ Γ₀ Δ u A)
    (ht : Pure pe t) (hu : Pure pe u) : Equiv pe Γ₀ Δ t u A ↔ ValidAt pe d e :=
  ⟨fun h => validAt_of_abortEquiv d e (.equiv h),
    PureAtomProofs.equiv_of_validAt (SplitProofs.pureProduct_of_atomic hpa) hΔ d e ht hu⟩

theorem abortEquiv_iff_validAt (hpa : PureAtomic (α := α) (Φ := Φ) pe) (hΔ : Atomic Δ)
    {t u : Tm Empty Φ n} (d : Derivation Φ Γ₀ Δ t A) (e : Derivation Φ Γ₀ Δ u A)
    (ht : Pure pe t) (hu : Pure pe u) : AbortEquiv pe Γ₀ Δ t u A ↔ ValidAt pe d e :=
  ⟨validAt_of_abortEquiv d e,
    fun h => .equiv (PureAtomProofs.equiv_of_validAt (SplitProofs.pureProduct_of_atomic hpa)
      hΔ d e ht hu h)⟩

/-- An effectful request observes its pure argument. -/
theorem validAt_request_iff (hpa : PureAtomic (α := α) (Φ := Φ) pe) (hΔ : Atomic Δ)
    {g : Φ} (hg : ¬ IsPure pe g) {t u : Tm Empty Φ n}
    (dt : Derivation Φ Γ₀ Δ t (instrSrc (τ := Ty α) g))
    (du : Derivation Φ Γ₀ Δ u (instrSrc (τ := Ty α) g))
    (ht : Pure pe t) (hu : Pure pe u) :
    ValidAt pe (.op dt) (.op du) ↔ Equiv pe Γ₀ Δ t u (instrSrc (τ := Ty α) g) :=
  ⟨PureAtomProofs.equiv_of_validAt_request (SplitProofs.pureProduct_of_atomic hpa)
    hΔ hg dt du ht hu,
    fun h => validAt_of_abortEquiv _ _ (.equiv (.op h))⟩

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom
