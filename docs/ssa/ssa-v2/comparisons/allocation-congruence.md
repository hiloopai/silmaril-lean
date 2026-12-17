# Base S2 · What changes with the allocation equation?

**The printed allocation equation restores all four [inline judgments][old].**
More generally, the heap table admits congruence under allocation from an
equation on **fresh replies only**. The empty equation table admits no
such general rule. With just the five standard actions, unrestricted S2
for the richer table remains undecided here. A [signature with one
additional action](signature-weakening.md) refutes S2 even with typed
heap equations and vector replacement.

[Neel Krishnaswami][notice] wrote *ssa-v2*, the calculus, heap schemas and
semantic proofs. See revision `80df7eaef18731316a51ccf036a32b6eb662b033`,
`notes/lab-assertions.md` §§1.1, 4.7–4.8, 4.10, 6.1 (S2),
`notes/lab-assertions-{theory,proof}.md` §1.3 and
`lean/SSA/{Ref/Sound,Std/{Specs,AxAgree}}.lean`. The congruence,
restoration and separation results here are new.

## Which equations are available?

All three instances use Krishnaswami's [123 base rules][rules], the five
standard action contracts, infinite decidable names and
`HeapTypicality.effects`. Only the region equation table varies.

| Judgment | What a table entry requires |
| --- | --- |
| `Escape.Proven` | [`Std.specs`][standard] has no entries. |
| [`WithAlloc`][defs] | Only `allocNew`, with separate **derivations** of both partial typings in the empty table, at the stated input and stoup. |
| `WithHeap` | [`RuleCorrespondence.baseSpecs`][heap] admits its listed heap schemas at two **semantically valid** partial typings. |

The ordinary `Der.ax` rule substitutes pure actuals and adds a frame
to a table entry. [`of_base`, `to_heap` and `sound`][api] prove the
two inclusions and validity of the middle system. These entries are
object-language equations. The Lean proofs assume no new axioms.

## Fresh allocation congruence

Start with any heap assertion `P`, stored value expression `v` and
stoup `L`. In the extended context, [`post v P`][defs] separates
the new cell from `P` and requires the reply to avoid all names
in the environment. Compare tails `r` and `s` there at `L.wk`.
Ordinary `congOp` would also require the comparison at nonfresh replies.

| [API][api] in `SSA.BasePreservation.AllocationCongruence` | Conclusion |
| --- | --- |
| `via_expansion` | In any table, lift the equation through `new` followed by a unit inhale of the initialized cell. |
| `typed_fresh` | An empty-table tail equation gives an equation of the two allocations in `WithAlloc`. |
| `heap_fresh` | A `WithHeap` tail equation gives that allocation equation in `WithHeap`. The premise may itself use heap axioms. |

The [proof][lifting] places freshness on the input to inhale. It
weakens the tail equation by unit, which carries no names. The
inhale's postcondition then entails the weakened premise. Apply
`congInhale`, then `congNew`, and use `allocNew` on both sides.
For `typed_fresh`, [endpoint extraction][endpoints] and `endpoints`
type both spellings in the empty table. For `heap_fresh`,
[heap soundness][sound] supplies the semantic endpoint conditions.
Neither result assumes weakening by a location.

## The same isolated cell

The [inline producer][old] allocates a numbered cell, observes the old
address and frees it. The observation can use another fresh cell
as its footprint. It refuses an allocation reply equal to an old
parameter. Crucially, on the fresh postcondition the resource and
the observation result are already known.

| [Inline API][inline] | Evidence |
| --- | --- |
| `erasure`, `equation`, `fresh` | [Eliminate the observation][body] on fresh inputs by `observeLaw`. Cross the allocation by `typed_fresh`. Direct allocation and free can be retyped at the stronger fresh exit and normalized by replacement. |
| `region`, `label`, `labels`, `weakenings` | [Compare][regions] both scheduler branches to the direct code. Normalize the choice of two identical direct branches and transfer the deterministic grade. [Reindex again][labels] below the constant address binder. |
| `typed_instance`, `separates_tables` | A specific expansion has both endpoint derivations, is valid and is rejected by `InlineModel.Interpreted`. The translation records the real allocation. The expanded term has no allocation and preserves the record. |
| `not_base_fresh` | Even at this fixed input, value and stoup, fresh allocation congruence is inadmissible in the empty table. It would imply the forbidden shifted region equation. |

All four restored judgments allow **arbitrary pure substitutions** of
the original two parameters, including adding a variable of any sort.
The typing conclusions keep totality, determinism and nonblocking.
The label equation allows every entry grade. No parameterized
replacement rule or other heap schema is needed. This argument
does not reconstruct arbitrary producers with unconfined inhales or
establish that every richer-table derivation weakens.

## Reproduce

The [public client][client] includes the general congruence and the
three tables at the same judgment. For example,

```lean
module
import Silmaril.SSA.BasePreservation.AllocationCongruence.Inline.Thms
open SSA.BaseStructure SSA.BasePreservation Escape AllocationCongruence

example (k : ℕ) :
    let j := wk Addr (ProducerTest.equation (JointExits.inlined ℕ k))
    ¬ Proven j ∧ WithHeap j :=
  ⟨InlineModel.not_shifted ℕ k, to_heap (Inline.weakenings ℕ k Addr .one).1⟩
```

```sh
mod=Silmaril.SSA.BasePreservation.AllocationCongruence.Inline.Thms
lake build --wfail +$mod
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/AllocationCongruence.lean
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/InlineModel.lean
lake env leanchecker --fresh $mod
make check CHECK_TARGETS="+$mod"
node tests/ssa/krishnaswami/check_docs.cjs
```

Use the same root for the [transitive axiom audit](../checks.md#checking-a-silmaril-checkout).

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[old]: inline-independence.md
[rules]: ../../../../Silmaril/SSA/Krishnaswami/Ref/Sound/Defs.lean
[standard]: ../../../../Silmaril/SSA/Krishnaswami/Std/Specs/Defs.lean
[heap]: ../../../../Silmaril/SSA/RuleCorrespondence/HeapRules.lean
[sound]: ../../../../Silmaril/SSA/RuleCorrespondence/Heap.lean
[defs]: ../../../../Silmaril/SSA/BasePreservation/AllocationCongruence/Defs.lean
[api]: ../../../../Silmaril/SSA/BasePreservation/AllocationCongruence/Thms.lean
[inline]: ../../../../Silmaril/SSA/BasePreservation/AllocationCongruence/Inline/Thms.lean
[lifting]: ../../../../Silmaril/Proofs/SSA/BasePreservation/AllocationCongruence/Expansion.lean
[body]: ../../../../Silmaril/Proofs/SSA/BasePreservation/AllocationCongruence/Inline/Body.lean
[regions]: ../../../../Silmaril/Proofs/SSA/BasePreservation/AllocationCongruence/Inline/Regions.lean
[labels]: ../../../../Silmaril/Proofs/SSA/BasePreservation/AllocationCongruence/Inline/Labels.lean
[endpoints]: base-endpoints.md
[client]: ../../../../tests/ssa/AllocationCongruence.lean
