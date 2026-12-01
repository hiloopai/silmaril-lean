module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.Pure.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.Pure

/-! # Declared-pure unit primitives in repaired LetCase

Fix any effect type `ε`, any `HasEff Φ ε` and any purity test `pe`. Suppose every
primitive that passes the test (`IsPure pe f`) has unit result (`PureUnit pe`).
Effectful primitives, all argument types and all bound contexts are
unrestricted, and the free context is empty. Then repaired LetCase equality at
`pe` is exactly `ValidAt pe`. `ValidAt pe` is the unchanged repaired LetIter
locally small validity class at purity test `pe`, applied to the embedded
derivations (`abortEquiv_iff_validAt`).

The proof never logs a pure call as a request.
- Natively, each declared-pure call `op f a` equals `let₁ a ()` (`erase_equiv`).
  This uses only `letBeta` on the pure call and unit eta.
- Semantically, `pureModel` answers declared-pure unit calls with `pure ()` and
  treats every other call as a pending request. It lies in the class
  (`prunP_of_validAt`). On erased terms it agrees with the all-effectful pending
  model (`prunP_eq_prun`), whose completeness (#6781) then applies.
- Equations of the all-effectful signature hold at every purity test
  (`abortEquiv_of_allTrue`).

Pure primitives with non-unit results are out of scope. A model in the class
must interpret them as pure arrows, which in `Type` are functions, and this
proof constructs no separating interpretation for them. One case needs no
separator: a declared-pure call from unit to empty makes every pair of typed
terms natively equal (`equiv_of_pure_unit_empty`), although no `Type` model
interprets that call.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.Pure

open LocallyNameless (AbortEquiv Derivation Equiv HasType Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}
  {n : Nat} {β : BoundCtx (Ty α) n} {A : Ty α}

/-- Erasing declared-pure unit calls is a native equation. -/
theorem erase_equiv (hpu : PureUnit (α := α) (Φ := Φ) pe) {t : Tm Empty Φ n}
    (h : HasType Φ Γ₀ β t A) : Equiv pe Γ₀ β t (erase pe t) A :=
  PureProofs.erase_equiv hpu h

/-- Erased terms call no declared-pure primitive. -/
theorem noPure_erase (t : Tm Empty Φ n) : NoPure pe (erase pe t) :=
  PureProofs.noPure_erase t

section AllEffectful

open scoped LetSeq.StraightLine.Structural

/-- Equations of the all-effectful signature hold at any purity test. -/
theorem abortEquiv_of_allTrue {a b : Tm Empty Φ n}
    (h : AbortEquiv (ε := Bool) false Γ₀ β a b A) : AbortEquiv pe Γ₀ β a b A :=
  PureProofs.abortEquiv_of_allTrue h

/-- Without declared-pure calls, `pureModel` is the pending-request model. -/
theorem prunP_eq_prun {t : Tm Empty Φ n} (d : Derivation Φ Γ₀ β t A) (hn : NoPure pe t)
    (ρ : BoundEnv (Val α) β) : prunP pe d ρ = prun d ρ :=
  PureProofs.prunP_eq_prun d hn ρ

end AllEffectful

/-- `pureModel` lies in the repaired class at purity test `pe`. -/
theorem prunP_of_validAt (hpu : PureUnit (α := α) (Φ := Φ) pe) {t u : Tm Empty Φ n}
    {d : Derivation Φ Γ₀ β t A} {e : Derivation Φ Γ₀ β u A}
    (h : ValidAt pe d e) (ρ : BoundEnv (Val α) β) : prunP pe d ρ = prunP pe e ρ :=
  PureProofs.prunP_of_validAt hpu h ρ

/-- Soundness of repaired equations at any purity test. -/
theorem validAt_of_abortEquiv {t u : Tm Empty Φ n}
    (d : Derivation Φ Γ₀ β t A) (e : Derivation Φ Γ₀ β u A)
    (h : AbortEquiv pe Γ₀ β t u A) : ValidAt pe d e :=
  PureProofs.validAt_of_abortEquiv d e h

/-- Completeness when declared-pure primitives return unit. -/
theorem abortEquiv_of_validAt (hpu : PureUnit (α := α) (Φ := Φ) pe) {t u : Tm Empty Φ n}
    (d : Derivation Φ Γ₀ β t A) (e : Derivation Φ Γ₀ β u A)
    (h : ValidAt pe d e) : AbortEquiv pe Γ₀ β t u A :=
  PureProofs.abortEquiv_of_validAt hpu d e h

/-- Repaired LetCase with declared-pure unit primitives is sound and complete
for the repaired class at the same purity test. -/
theorem abortEquiv_iff_validAt (hpu : PureUnit (α := α) (Φ := Φ) pe) {t u : Tm Empty Φ n}
    (d : Derivation Φ Γ₀ β t A) (e : Derivation Φ Γ₀ β u A) :
    AbortEquiv pe Γ₀ β t u A ↔ ValidAt pe d e :=
  ⟨validAt_of_abortEquiv d e, abortEquiv_of_validAt hpu d e⟩

/-- A declared-pure call from unit to empty collapses every typed hom-set. -/
theorem equiv_of_pure_unit_empty {f : Φ} (hf : IsPure pe f)
    (hsrc : instrSrc (τ := Ty α) f = .unit) (htrg : instrTrg (τ := Ty α) f = .empty)
    {t u : Tm Empty Φ n} (ht : HasType Φ Γ₀ β t A) (hu : HasType Φ Γ₀ β u A) :
    Equiv pe Γ₀ β t u A :=
  PureProofs.equiv_of_pure_unit_empty hf hsrc htrg ht hu

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.Pure
