module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.AdaptiveAlias.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.AdaptiveMixed

/-! # One adaptive layer with arbitrary mixed branch lists

`sumCase_mixed_iff` covers a case on a fixed declared-pure sum query
`f(arg)`. Each branch, on each side of the comparison, binds an arbitrary list
of fixed pure non-product queries, followed by a product-calling body.
- Keys may use the payload.
- They may reuse `f`.
- They may repeat the weakened prefix key `branchKey f arg` exactly, at any
  positions.

Such programs are valid-equal exactly when natively equal.

The proof normalizes each branch of each program natively, uniformly in
the list:
- `bind_beta` turns the list into one substitution of its query terms. Every
  exact repeat is the prefix query itself (`keySubst`).
- Inside the branch the prefix query is the payload's injection
  (`alias_collapse`, and its right companion `alias_collapse_inr`, both by
  `case_known`). So every repeat becomes `inl a`, respectively `inr b`.
- The substitution with injections is the substitution of a filtered,
  duplicate-free list without the prefix key, read along the typed slot map
  `subSlots`. Repeats go to the injection; other entries go to their own
  answer.

Validity transfers to the normal forms by soundness and transitivity, and
`AdaptiveAlias.sumCase_keys_iff` applies to them. One admissible choice
serves each tested run. Non-aliasing is used only at the separated
environments of that reflection.

Multiple adaptive layers, where a branch body cases on a branch query's
answer to key further queries, would need more:
- a path-indexed pin environment assigning compatible answers along every
  branch path;
- the same separated-key argument at every layer;
- an exact-repeat collapse for repeats of any earlier layer's key under
  nested injections.
None of this is done here.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.AdaptiveMixed

open LocallyNameless (AbortEquiv Derivation HasType Pure Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {n : Nat}
  {Δ : BoundCtx (Ty α) n} {f : Φ} {A B C : Ty α}

/-- An exactly repeated pure sum query at the head of its right branch is the
right injection of the payload. -/
theorem alias_collapse_inr {e : Tm Empty Φ n} {k : Tm Empty Φ (n + 2)} {l : Tm Empty Φ (n + 1)}
    (pe' : Pure pe e) (te : HasType Φ Γ₀ Δ e (.coprod A B))
    (tl : HasType Φ Γ₀ (Δ.snoc A) l C)
    (tk : HasType Φ Γ₀ ((Δ.snoc B).snoc (.coprod A B)) k C) :
    AbortEquiv pe Γ₀ Δ (.case e l (.let₁ (e.rename Fin.succ) k))
      (.case e l (Tm.instantiate k (.inr (.bv 0)))) C :=
  .equiv (AdaptiveMixedProofs.alias_collapse_inr pe' te tl tk)

/-- Completeness for one adaptive layer with arbitrary mixed branch lists. -/
theorem sumCase_mixed_iff (hps : PureSum (α := α) (Φ := Φ) pe) (hf : IsPure pe f)
    (htrg : instrTrg (τ := Ty α) f = .coprod A B) (arg : Symbol Δ (instrSrc (τ := Ty α) f))
    {kl kl' kr kr' : Nat} (ql : Fin kl → Query Φ (Δ.snoc A)) (ql' : Fin kl' → Query Φ (Δ.snoc A))
    (qr : Fin kr → Query Φ (Δ.snoc B)) (qr' : Fin kr' → Query Φ (Δ.snoc B))
    (hql : ∀ i, IsPure pe (ql i).op ∧ ¬ ProdTy (instrTrg (τ := Ty α) (ql i).op))
    (hql' : ∀ i, IsPure pe (ql' i).op ∧ ¬ ProdTy (instrTrg (τ := Ty α) (ql' i).op))
    (hqr : ∀ i, IsPure pe (qr i).op ∧ ¬ ProdTy (instrTrg (τ := Ty α) (qr i).op))
    (hqr' : ∀ i, IsPure pe (qr' i).op ∧ ¬ ProdTy (instrTrg (τ := Ty α) (qr' i).op))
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
  AdaptiveMixedProofs.sumCase_mixed_iff hps hf htrg arg ql ql' qr qr' hql hql' hqr hqr'
    dl dl' dr dr' hbl hbl' hbr hbr'

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.AdaptiveMixed
