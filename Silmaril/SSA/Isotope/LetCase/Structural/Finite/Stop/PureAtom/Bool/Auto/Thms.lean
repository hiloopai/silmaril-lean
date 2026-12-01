module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Auto.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Surface.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Auto

/-! # Completeness for adaptive Boolean programs without key tables

`surface_iff_auto`: for `PureSum pe` and an atomic context, any two `AProg`
programs are valid-equal exactly when natively equal. No key table or
coverage hypothesis is supplied.

- The table is `keyTable P Q`, the reachable grounded keys of both programs
  with duplicates removed. Repeated keys, on one path or across paths and
  programs, therefore share one entry. Coverage is proved from membership
  (`covered_of_subset`).
- Equal keys, meaning the same operator and the same argument code at the
  canonical inputs, are the same typed query (`key_identity`). The proof
  substitutes the operator equality and uses injectivity of code encoding,
  of symbolic evaluation and of `Free.ofSymbol`.
- Programs with no reachable query are leaves, handled by leaf reflection.

The construction uses classical decidable equality on keys, so it shows
existence and is not an evaluator. Grammar limits are unchanged: arguments
are symbolic constructor selections, leaves depend on the history only
through `branch`, and there is no dependence on effectful replies.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool

open LocallyNameless (AbortEquiv Derivation)
open Reply (Γ₀)
open Stop.Pure (ValidAt)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {n : Nat}
  {Δ : BoundCtx (Ty α) n} {A : Ty α}

/-- Equal keys at the canonical inputs are the same typed query. -/
theorem key_identity (hΔ : Atomic Δ) {p q : QKey Φ Δ}
    (h : (p.1, encode ((Free.ofSymbol (Φ := Φ) (pe := pe) p.2).eval (codeEnv hΔ))) =
      (q.1, encode ((Free.ofSymbol (Φ := Φ) (pe := pe) q.2).eval (codeEnv hΔ)))) : p = q :=
  BoolProofs.key_identity hΔ h

/-- Adaptive Boolean surface programs are valid-equal exactly when natively
equal, with the key table computed from the programs. -/
theorem surface_iff_auto (hps : PureSum (α := α) (Φ := Φ) pe) (hΔ : Atomic Δ)
    (P Q : AProg Φ pe Δ A 0) (d : Derivation Φ Γ₀ Δ P.term A) (e : Derivation Φ Γ₀ Δ Q.term A) :
    AbortEquiv pe Γ₀ Δ P.term Q.term A ↔ ValidAt pe d e :=
  BoolProofs.surface_iff_auto hps hΔ P Q d e

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool
