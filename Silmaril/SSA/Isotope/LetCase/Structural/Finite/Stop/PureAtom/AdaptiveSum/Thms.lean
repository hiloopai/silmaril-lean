module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ReplyQuery.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.AdaptiveSum

/-! # Queries keyed on the payload of a sum query

`sumCase_lists_iff` covers a case on a fixed declared-pure sum query
`f(arg) : A + B`. Each branch binds its own list of fixed declared-pure
queries with non-product results. The left branch's keys are over `Δ` and
the payload, so they may use the payload, and similarly on the right. Then
come product-calling bodies. Such programs are valid-equal exactly when
natively equal, provided no branch query uses the operator `f`.

The proof tests the left branch at a payload `v` and an environment. Fix any
admissible choice; the prefix choice is overridden at the evaluated key of
`f(arg)` to answer `inl v`, and the overridden choice is still admissible.
Validity then equates the left branches in the overridden model. The
branches never call `f`: their queries avoid it by hypothesis, and
product-calling bodies cannot call a non-product pure primitive. So the
branch runs are the runs in the original model, by an explicit choice
agreement (`mrun_congr_avoid`). This gives `ChoiceRuns` for the branches,
and `lists_reflect_runs` applies to each. Distinct branch keys may still
alias at some inputs; the reflection uses only separated inputs.

Limits:
- A branch query with operator `f` could alias the prefix key, for example
  `f(a)` when `a` equals `arg`. Then overriding the prefix would change it,
  so such queries are excluded.
- Only one adaptive layer is covered: branch bodies are product-calling and
  so cannot case on a branch query's answer to key a further query.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.AdaptiveSum

open LocallyNameless (AbortEquiv Derivation Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {n : Nat}
  {Δ : BoundCtx (Ty α) n} {f : Φ} {A B C : Ty α}

/-- Completeness for one sum query whose payload keys the branch queries. -/
theorem sumCase_lists_iff (hps : PureSum (α := α) (Φ := Φ) pe) (hf : IsPure pe f)
    (htrg : instrTrg (τ := Ty α) f = .coprod A B) (arg : Symbol Δ (instrSrc (τ := Ty α) f))
    {kl kl' kr kr' : Nat} (ql : Fin kl → Query Φ (Δ.snoc A)) (ql' : Fin kl' → Query Φ (Δ.snoc A))
    (qr : Fin kr → Query Φ (Δ.snoc B)) (qr' : Fin kr' → Query Φ (Δ.snoc B))
    (hql : ∀ i, (ql i).op ≠ f ∧ IsPure pe (ql i).op ∧ ¬ ProdTy (instrTrg (τ := Ty α) (ql i).op))
    (hql' : ∀ i, (ql' i).op ≠ f ∧ IsPure pe (ql' i).op ∧ ¬ ProdTy (instrTrg (τ := Ty α) (ql' i).op))
    (hqr : ∀ i, (qr i).op ≠ f ∧ IsPure pe (qr i).op ∧ ¬ ProdTy (instrTrg (τ := Ty α) (qr i).op))
    (hqr' : ∀ i, (qr' i).op ≠ f ∧ IsPure pe (qr' i).op ∧ ¬ ProdTy (instrTrg (τ := Ty α) (qr' i).op))
    {bl : Tm Empty Φ (n + 1 + kl)} {bl' : Tm Empty Φ (n + 1 + kl')}
    {br : Tm Empty Φ (n + 1 + kr)} {br' : Tm Empty Φ (n + 1 + kr')}
    (dl : Derivation Φ Γ₀ (answerCtx _ ql) bl C) (dl' : Derivation Φ Γ₀ (answerCtx _ ql') bl' C)
    (dr : Derivation Φ Γ₀ (answerCtx _ qr) br C) (dr' : Derivation Φ Γ₀ (answerCtx _ qr') br' C)
    (hbl : ProdCalls (α := α) pe bl) (hbl' : ProdCalls (α := α) pe bl')
    (hbr : ProdCalls (α := α) pe br) (hbr' : ProdCalls (α := α) pe br') :
    AbortEquiv pe Γ₀ Δ (.case (.op f arg.term) (bindQueries ql bl) (bindQueries qr br))
        (.case (.op f arg.term) (bindQueries ql' bl') (bindQueries qr' br')) C ↔
      ValidAt pe (.case (opDerivation htrg arg.derivation) (bindDerivation ql dl) (bindDerivation qr dr))
        (.case (opDerivation htrg arg.derivation) (bindDerivation ql' dl') (bindDerivation qr' dr')) :=
  AdaptiveSumProofs.sumCase_lists_iff hps hf htrg arg ql ql' qr qr' hql hql' hqr hqr' dl dl' dr dr'
    hbl hbl' hbr hbr'

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.AdaptiveSum
