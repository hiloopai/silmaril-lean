# Base S7 · Changing either parallel thread

Neel Krishnaswami’s *ssa-v2*, [notice](../../../../../NOTICES/KrishnaswamiSSA/README.md),
`80df7eaef18731316a51ccf036a32b6eb662b033`.
Compare `notes/lab-assertions.md` §6.1,
`notes/lab-assertions-theory.md` §§1.8, 8.3 and
`notes/lab-assertions-par.md` §§1.2, 1.4.

These new proofs concern the extra `par` constructor in the **base**
`lean/SSA/Ref/Sound.lean`. Take `Std.specs` and
`HeapTypicality.effects`. All 123 rules are allowed and the axiom
table is empty. The base system lacks a parallel equation rule.
The parallel note discusses additional rules and relations.

| Question at a `par` head | [API in `SSA.BasePreservation.Parallel`][api] |
| --- | --- |
| Can structural rules or effect transfer improve on the parallel rule? | `head_grade` forces partial mode and `Fx.none` whenever the input admits even one environment and heap. An empty precondition can use the bottom rule. |
| Can either thread be rewritten at the original contract? | **Yes for embedded λ_lab.** `rewrite_iff` permits any `LEqv` calculation in either thread or the continuation, independently. A component left unchanged may contain ghosts or nested parallel code. |
| Is the base equation a congruence even for embedded stoup β? | **No.** `jump_base` equates a pure jump with its identity binding. `pair_type`, `pair_tree`, `pair_valid` and `pair_iff` give four typable spellings with identical trees but four distinct equation classes. Even swapping the differently spelled threads is underivable here. |
| Does unrestricted refined stoup β preserve typing? | **Neither direction, on either side.** `contraction` and `expansion` give a partial typing and exclude *every* mode and grade on the other side. The two failures use different ghost programs. |

## Why a missing congruence rule matters

[The test][defs] selects parallel nodes by the outer constructor of
the left or right thread, or selects all of them. It replaces each
selected node with an inhale of the empty type. It leaves the other
nodes’ threads intact. [`Test.check`][test] replays any derivation
after this change, on both sides of every equation. The transformation
commutes with value and stoup substitution. The replacement has a
partial typing with no effect promises at any input and exit.

[This inhale][grade] has neither an exit nor a divergent run. Each
of the three effect predicates requires at least one of the two.
[Selecting a single side][distinct] can block one pure parallel
program while the other still returns. Soundness then excludes
**all** derivations of the equation. This proves a syntactic
limitation even when there is no interference.

## Why neither ghost failure disappears

[`project`][transport] extracts a typing of the unit thread from a
typing of the composition with an immediate unit return as sibling
and continuation. [Framing][return] recovers any part of the input
assigned to that sibling. `beside_iff` gives both directions in
partial mode at `Fx.none` when the thread satisfies `RTm.Thr`.
[Instantiate][ghost] this with the [read and observation](../../ssa-base-structure.md)
or the [cell-release round trip](base-invariant.md). The stoup step
preserves the entire tree and therefore also the thread predicate.

This resolves the two thread positions at a **parallel head**.
It does not supply an equation for arbitrary enclosing contexts, an
interference congruence for arbitrary base equations, or a result
about the distinct threaded judgments. See also
[embedded sequential β](base-total-exits.md).

## Public client

```lean
import Silmaril.SSA.BasePreservation.Parallel.Thms

open SSA SSA.Ref SSA.BasePreservation.Parallel SSA.BasePreservation.Escape

-- One stoup contraction in the left thread.
example :
    let j := Judg.eqReg (𝓔 := HeapTypicality.effects ℕ)
      (exit ℕ) (pair ℕ true false) (pair ℕ false false) .emp
    j.Valid ∧ ¬ Proven j := by
  exact ⟨pair_valid _ _ _ _, fun h => Bool.noConfusion ((pair_iff _ _ _ _).mp h).1⟩

-- The two spellings agree even as trees when the thread uses ghosts.
example {Γ : Ctx SSA.Std.sig} {k : SSA.Std.sig.LTy}
    (r : RTm (SSA.Std.model ℕ) Γ k .reg)
    (t : RTm (SSA.Std.model ℕ) Γ (.arr .unit) (.lab k))
    (γ : (SSA.Std.model ℕ).env Γ) (left : Bool) :
    (beside left (r.ssubst t)).den γ = (beside left (.slet t r)).den γ := by
  cases left <;> simp [beside, RTm.den, RTm.den_ssubst]

#check rewrite_iff
#check contraction ℕ true
#check expansion (N := ℕ) (Γ := []) false ((), 0)
```

```sh
mod=Silmaril.SSA.BasePreservation.Parallel.Thms
lake build --wfail +$mod
lake env leanchecker --fresh $mod
```

[api]: ../../../../../Silmaril/SSA/BasePreservation/Parallel/Thms.lean
[defs]: ../../../../../Silmaril/SSA/BasePreservation/Parallel/Defs.lean
[test]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/Parallel/Cut.lean
[grade]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/Parallel/Grade.lean
[distinct]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/Parallel/Separation.lean
[transport]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/Parallel/Transport.lean
[return]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/Parallel/Return.lean
[ghost]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/Parallel/Beside.lean
