# Base S2 · Adding one address can destroy derivability

**Unrestricted syntactic weakening fails separately for region and
label equations and for region and label typings.** Take the original
five heap contracts with no region axioms. The [inline producer][inline] and
its specification have a derivable region equation. After adding one
address, the equation remains semantically valid on every framed input
but has **no derivation**. Even restricting the new address to be fresh
and allowing *any* exit assertion and effect cannot recover the equation.

[Neel Krishnaswami][notice] wrote *ssa-v2*, the calculus, standard heap,
replacement rule and semantic soundness proofs. See revision
`80df7eaef18731316a51ccf036a32b6eb662b033`,
`notes/lab-assertions.md` §§1.1, 4.7–4.8, 4.10, 6.1 (S2),
`notes/lab-assertions-{theory,proof}.md` §1.3 and
`lean/SSA/{Ref/{Replace,Sound},Std/Specs}.lean`.
The interpretation and independence proof here are new. The printed
signature in §1.1 requires heap equations from §§4.7–4.8. The result
concerns **Lean's empty-table instance** and leaves S2 with those
additional equations undecided. [Typed allocation expansion](allocation-congruence.md)
restores all four examples here, even under arbitrary pure substitutions.

## Exact judgment

S2 asks whether adding an unused value parameter preserves **every
derivable judgment**, with its original mode and grade. The note's
consequence argument works for freshness on entry. Replacement also
checks freshness at the producer's **exit**. A new name narrows that
exit, while weakening the old assertion still allows the name there.
This gap in the induction alone says nothing about other derivations.

Let `q` and `d` be address parameters. The owned input is just
`q ↦ 0`. Allocate a cell containing any natural number `k`. Observe
`q` and free it inline. Return unit. The [observation][program] checks
that the allocation reply is fresh for the parameters and that **some**
fresh key holds `k` beside the old cell. It need not identify that key
with the reply. The output contract leaves one isolated numbered cell.
For each fresh witness the result and heap are unique. Isolation
means that deleting the output cell removes the only occurrence of
its key. S2 has no isolation hypothesis. Isolation alone does not
refute weakening. [Plain allocation][isolated] passes the equation
test even with an isolated output.

Use [`Proven`][proven] with infinite decidable names, finite standard
heaps, [`Std.specs`][specs] (read, write, allocate, free, choice) and
`HeapTypicality.effects`. All [123 rules][rules] are available,
including both forms of action typing, every equation rule and effect
transfer. The `ax` premise is empty. There is no added renaming,
fresh-action congruence or weakening rule.

For `p = JointExits.inlined N k`, take
[`j = ProducerTest.equation p`][judgment]. The stoup accepts any heap
at a unit return with effect `one`. The comparison is directly with
`RTm.specTm p.P p.Q`, with no caller or extra frame. `wk Addr j`
weakens both programs, entry and stoup. `ProducerTest.fresh p`
additionally requires the new parameter `z` to avoid the original
environment's support. Both endpoints still typecheck.

| [Public theorem][api] in `SSA.BasePreservation.InlineModel` | Conclusion |
| --- | --- |
| `counterexample`, `s2_false` | `Proven j ∧ (wk Addr j).Valid ∧ ¬ Proven (wk Addr j)`. The universal law for the four judgments fails at a region equation. |
| `endpoints` | At the actual shifted stoup and entry the producer has a total nonblocking typing and the specification has a partial typing. |
| `isolated`, `not_at`, `not_fresh` | The producer is live, isolated on every input and in [`IsolatedCell.Remaining`][isolated]. No stoup works on the fresh entries. |
| `not_inline` | There is no proof equating the two shifted spellings on those entries. The [block spelling][block] has its own derivable comparison. |
| `label_counterexample` | At every grade the equation between constant address labels is derivable. Its weakening is valid and underivable. |
| `typing_counterexamples`, `region_nb`, `no_determinism` | A total deterministic nonblocking scheduler and its label lose every derivable deterministic grade in either mode. The shifted region retains a total nonblocking typing. |
| `strict_extension` | [Parameterized replacement][extension] derives this exact shifted judgment. General elimination of that extra inference is impossible. |

## Why transitivity cannot help

[`instrument`][model] translates both regions and labels to the same
heap language. It reserves two distinct cells at `d` and `z`, disjoint
from the owned heap. Before each allocation it writes 1 to `d` on a
selected tail and otherwise to `z`, which already holds 1. Parallel
thread bodies stay unchanged. This extra write belongs only to the
interpretation used to refute derivability.

| Proof obligation | Why it holds |
| --- | --- |
| [Selection][selector] | Outside a finite set of replies the observation exposes the inline free and exchangeable ownership of `z`. Reply `d` disables it on every heap. Since the frame of [ordinary congruence][alloc] omits the reserved key `d`, its postcondition admits that reply. Neither typed tail can be selected. |
| [Substitutions][transport] and [name generation][comm] | The test is equivariant and stable under stoup substitution. At fresh names its two cofinite quantifiers commute. The write can move past generation by comparing two total one-name prefixes. |
| [Typing][typing] and [ownership][reserve] | Normally the record may contain any number. For total typings whose exit excludes conflicting splits at `z`, its initial number is preserved. [Inline inversion][loss] forbids a hit. Total continuations propagate conflicting splits, including feedback at smaller measures. Meet combines entries at the same exit. |
| [Effects][reserve] and [replacement][replace] | Recover grade obligations at a common fresh exit representative. Read-only invariance uses uniqueness of the reserved part in a whole heap. One-name uniqueness rules out a crossing at a parameter. Fix the record separately at each initial number and compare both producers to the same framed contract. |
| [Labels][lab] and [regions][reg] | Eliminate the four structural frame rules by [`der_iff_noFrame`][structure]. Simultaneous induction proves `sound` for all four judgments, including loop simulation, determinacy and transitivity. |

By `agree`, any derivable equation would also hold after translation.
[Choose][separation] pairwise distinct `q, d, z` with record 0.
The translated inline producer is total and leaves 1 at `d`.
The specification contains no allocation and preserves 0 there.
A common returning run would require both values at that same key.
The general test `separate` needs totality on only the writing side.

## From equations to typings

Let the [physical scheduler][scheduler] choose between the inline
producer and direct allocation followed by free. Replacement identifies
the choice and the direct implementation with the same specification.
Effect transfer gives the choice the direct implementation's deterministic
grade. After weakening, both translated branches are still total.
By `schedule_agree`, a deterministic grade would make their framed
outcomes agree. Only the inline branch changes the record.

For both label examples, [constant abstraction][abstraction] uses
the original derivation and ordinary weakened body typings.
If the label judgment weakened, applying the label to the newest
address would give the forbidden body equation or deterministic typing.

## Rule changes and limits

The source programs have no distinguishing machine observation.
The earlier [typing obstruction][loss] alone could not rule out
intermediate equations. The interpretation rules them out in the
specified calculus. A support-preserving substitution remains
[admissible][structure]. Here forgetting `z` shrinks support.
The negative theorem concerns the pinned one-name rule. It does not
cover vector replacement, extra contracts, or a richer equation table
such as [`RuleCorrespondence.baseSpecs`][table] with `allocNew`.

The [parameterized rule][extension] leaves both tables unchanged.
It checks the total nonblocking producer at its **formal** parameters,
with exact input and unique output per witness. At a pure substitution
of those parameters it requires both partial endpoint typings in the
**caller** context, including its frame and continuation.
`Parameters.Checked.sound` and `Checked.weaken` give a sound extension.
Its new equations are not generally admissible in `Ref.Der`.

[Witness-dependent implementations][witness] require uniformly
visible outputs. The visible case of S2 and the two general record
equations remain separate questions.

## Reproduce

The [public client][client] spells out both judgments and uses the
general model on label equations. A minimal client is

```lean
module
import Silmaril.SSA.BasePreservation.InlineModel.Thms
open SSA.BaseStructure SSA.BasePreservation Escape

example (k : ℕ) :
    let j := ProducerTest.equation (JointExits.inlined ℕ k)
    Proven j ∧ (wk Addr j).Valid ∧ ¬ Proven (wk Addr j) :=
  InlineModel.counterexample ℕ k
```

```sh
mod=Silmaril.SSA.BasePreservation.InlineModel.Thms
lake build --wfail +$mod
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/InlineModel.lean
lake env leanchecker --fresh $mod
make check CHECK_TARGETS="+$mod"
node tests/ssa/krishnaswami/check_docs.cjs
```

Use the same root for the [transitive axiom audit](../checks.md#checking-a-silmaril-checkout).

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[inline]: ../../../../Silmaril/SSA/BasePreservation/JointExits/Example/Defs.lean
[program]: ../../../../Silmaril/SSA/BasePreservation/ObservedBlock/Example/Defs.lean
[proven]: ../../../../Silmaril/SSA/BasePreservation/Escape/Defs.lean
[specs]: ../../../../Silmaril/SSA/Krishnaswami/Std/Specs/Defs.lean
[rules]: ../../../../Silmaril/SSA/Krishnaswami/Ref/Sound/Defs.lean
[judgment]: ../../../../Silmaril/SSA/BasePreservation/ProducerTest/Defs.lean
[api]: ../../../../Silmaril/SSA/BasePreservation/InlineModel/Thms.lean
[model]: ../../../../Silmaril/SSA/BasePreservation/InlineModel/Defs.lean
[selector]: ../../../../Silmaril/SSA/BasePreservation/InlineModel/Selector/Thms.lean
[structure]: ../../../../Silmaril/SSA/BaseStructure/Thms.lean
[alloc]: ../../../../Silmaril/Proofs/SSA/BasePreservation/InlineModel/Allocation.lean
[transport]: ../../../../Silmaril/Proofs/SSA/BasePreservation/InlineModel/Transport.lean
[comm]: ../../../../Silmaril/Proofs/SSA/BasePreservation/InlineModel/Commutation.lean
[typing]: ../../../../Silmaril/Proofs/SSA/BasePreservation/InlineModel/Typing.lean
[reserve]: ../../../../Silmaril/Proofs/SSA/BasePreservation/InlineModel/Reserved.lean
[replace]: ../../../../Silmaril/Proofs/SSA/BasePreservation/InlineModel/Replacement.lean
[lab]: ../../../../Silmaril/Proofs/SSA/BasePreservation/InlineModel/LabelEquations.lean
[reg]: ../../../../Silmaril/Proofs/SSA/BasePreservation/InlineModel/RegionEquations.lean
[separation]: ../../../../Silmaril/Proofs/SSA/BasePreservation/InlineModel/Separation.lean
[isolated]: base-isolated-cell.md
[loss]: inline-loss.md
[block]: observed-block.md
[extension]: base-parameters.md
[witness]: base-witness-programs.md
[client]: ../../../../tests/ssa/InlineModel.lean
[scheduler]: ../../../../Silmaril/Proofs/SSA/BasePreservation/InlineModel/Scheduler.lean
[abstraction]: base-abstraction.md
[table]: ../../../../Silmaril/SSA/RuleCorrespondence/HeapRules.lean
