module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.AdaptiveAlias.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.AdaptiveSum.Thms
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Sum.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.AdaptiveAlias

/-! # Payload-keyed queries that reuse the prefix operator

This strengthens `AdaptiveSum.sumCase_lists_iff` for one adaptive layer.

- `sumCase_keys_iff`: branch queries may reuse the operator `f` of the sum
  query `f(arg)`, with any typed key other than the weakened prefix key
  `branchKey f arg`.
  - To test a branch, one admissible choice is overridden at the evaluated
    prefix key and used for the whole run.
  - At a separated branch environment, distinct typed keys have distinct
    codes (`query_eq_of_key`). This holds even for `f(payload)` against the
    weakened `f(arg)`, which alias at inputs where the payload equals the
    argument. So every branch answer agrees with the original model at its
    evaluated key.
  - No semantic non-aliasing at all inputs is assumed.
- `alias_collapse`: an exactly repeated prefix query at the head of its left
  branch is natively the known injection:
  `case e of inl a ⇒ (y ← e; k) | inr _ ⇒ r` equals
  `case e of inl a ⇒ k[y := inl a] | inr _ ⇒ r` for any pure `e`.
  - It reads the repeat from the bound scrutinee by `letBeta`, then applies
    `case_known`. The repeat gets the answer compatible with the already
    chosen payload; it is never pinned independently.

Scope:
- an exact repeat is collapsed natively only as the head binding of the left
  branch, before any other branch query;
- `sumCase_keys_iff` itself requires all branch keys distinct from the
  prefix key;
- general mixed lists, with repeats anywhere and also after other queries,
  and further adaptive layers are not assembled here.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.AdaptiveAlias

open LocallyNameless (AbortEquiv Derivation HasType Pure Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {n : Nat}
  {Δ : BoundCtx (Ty α) n} {f : Φ} {A B C : Ty α}

/-- Completeness when branch queries reuse the prefix operator at distinct
typed keys. -/
theorem sumCase_keys_iff (hps : PureSum (α := α) (Φ := Φ) pe) (hf : IsPure pe f)
    (htrg : instrTrg (τ := Ty α) f = .coprod A B) (arg : Symbol Δ (instrSrc (τ := Ty α) f))
    {kl kl' kr kr' : Nat} (ql : Fin kl → Query Φ (Δ.snoc A)) (ql' : Fin kl' → Query Φ (Δ.snoc A))
    (qr : Fin kr → Query Φ (Δ.snoc B)) (qr' : Fin kr' → Query Φ (Δ.snoc B))
    (hql : ∀ i, ql i ≠ branchKey f arg A ∧ IsPure pe (ql i).op ∧
      ¬ ProdTy (instrTrg (τ := Ty α) (ql i).op))
    (hql' : ∀ i, ql' i ≠ branchKey f arg A ∧ IsPure pe (ql' i).op ∧
      ¬ ProdTy (instrTrg (τ := Ty α) (ql' i).op))
    (hqr : ∀ i, qr i ≠ branchKey f arg B ∧ IsPure pe (qr i).op ∧
      ¬ ProdTy (instrTrg (τ := Ty α) (qr i).op))
    (hqr' : ∀ i, qr' i ≠ branchKey f arg B ∧ IsPure pe (qr' i).op ∧
      ¬ ProdTy (instrTrg (τ := Ty α) (qr' i).op))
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
  ⟨fun h => Stop.Pure.validAt_of_abortEquiv _ _ h,
    AdaptiveAliasProofs.sumCase_keys_reflect hps hf htrg arg ql ql' qr qr' hql hql' hqr hqr'
      dl dl' dr dr' hbl hbl' hbr hbr'⟩

/-- An exactly repeated pure sum query at the head of its left branch is the
known injection of the payload. -/
theorem alias_collapse {e : Tm Empty Φ n} {k : Tm Empty Φ (n + 2)} {r : Tm Empty Φ (n + 1)}
    (pe' : Pure pe e) (te : HasType Φ Γ₀ Δ e (.coprod A B))
    (tk : HasType Φ Γ₀ ((Δ.snoc A).snoc (.coprod A B)) k C) (tr : HasType Φ Γ₀ (Δ.snoc B) r C) :
    AbortEquiv pe Γ₀ Δ (.case e (.let₁ (e.rename Fin.succ) k) r)
      (.case e (Tm.instantiate k (.inl (.bv 0))) r) C :=
  .equiv (AdaptiveAliasProofs.alias_collapse pe' te tk tr)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.AdaptiveAlias
