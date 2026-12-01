module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Mixed.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Mixed.Reflection

/-! # Mixed continuations with declared-pure atom results

Fix any effect type, `HasEff Φ ε` and purity test `pe` with `PureAtomic pe`,
the empty free context and an atomic bound context. Terms are arbitrary: an
effectful reply may feed declared-pure calls whose results later requests
consume. Repaired LetCase equality at `pe` is exactly the unchanged class
`Stop.Pure.ValidAt pe` (`abortEquiv_iff_validAt`).

- Native replay (`normalize`): every term equals a head `PHead`. A head is a
  symbolic return or an effectful request with a symbolic argument `Free`,
  followed by one head per reply shape. Declared-pure calls are application
  nodes inside symbolic values, never requests.
- Separation (`abortEquiv_of_crun`): the code model compares heads at the
  canonical input codes. Each reply shape receives fresh input tags beyond the
  current bound, distinct from the earlier inputs and, by constructor, from
  every application code. Continuations are compared at those replies and
  reassembled by shape extensionality at `pe` (`shape_ext_at`).

Not covered: non-atomic bound contexts, named free contexts, and declared-pure
results other than atoms (unit results are `Stop.Pure`).
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Mixed

open LocallyNameless (AbortEquiv Derivation HasType Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}
  {n : Nat} {Δ : BoundCtx (Ty α) n} {A : Ty α}

/-- Shape extensionality at any purity test. -/
theorem shape_ext_at (X : Ty α) {Γ : BoundCtx (Ty α) n} {D : Ty α}
    {t u : Tm Empty Φ (n + 1)}
    (dt : HasType Φ Γ₀ (Γ.snoc X) t D) (du : HasType Φ Γ₀ (Γ.snoc X) u D)
    (h : ∀ s : Shape X, AbortEquiv pe Γ₀ (s.extend Γ).2 (s.open Γ t) (s.open Γ u) D) :
    AbortEquiv pe Γ₀ (Γ.snoc X) t u D :=
  MixedProofs.shape_ext_at X dt du h

/-- Every term at an atomic context replays to a head. -/
theorem normalize (hpa : PureAtomic (α := α) (Φ := Φ) pe) (hΔ : Atomic Δ) {t : Tm Empty Φ n}
    (d : Derivation Φ Γ₀ Δ t A) : PNormalizes Φ pe Δ A t :=
  MixedProofs.pnormalize_atomic (SplitProofs.pureProduct_of_atomic hpa) hΔ d

/-- Equal code-model runs at the canonical input codes reflect. -/
theorem abortEquiv_of_crun (hpa : PureAtomic (α := α) (Φ := Φ) pe) (hΔ : Atomic Δ)
    {t u : Tm Empty Φ n} (d : Derivation Φ Γ₀ Δ t A) (e : Derivation Φ Γ₀ Δ u A)
    (eq : crun pe d (codeEnv hΔ) = crun pe e (codeEnv hΔ)) : AbortEquiv pe Γ₀ Δ t u A :=
  MixedProofs.abortEquiv_of_crun (SplitProofs.pureProduct_of_atomic hpa) hΔ d e eq

/-- Repaired LetCase with declared-pure atom results is sound and complete at
atomic contexts. -/
theorem abortEquiv_iff_validAt (hpa : PureAtomic (α := α) (Φ := Φ) pe) (hΔ : Atomic Δ)
    {t u : Tm Empty Φ n} (d : Derivation Φ Γ₀ Δ t A) (e : Derivation Φ Γ₀ Δ u A) :
    AbortEquiv pe Γ₀ Δ t u A ↔ ValidAt pe d e :=
  MixedProofs.abortEquiv_iff_validAt (SplitProofs.pureProduct_of_atomic hpa) hΔ d e

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Mixed
