# Local actions do not suffice for label uniformity

**Neel Krishnaswami** designed the concurrent SSA calculus, its pool
observations and the label rule `fix-unif` in *ssa-v2*. See the
[source notice](../../../NOTICES/KrishnaswamiSSA/README.md). The resource
model, closed label terms and negative result below are new Silmaril work.

## Result

A pure label map sends a name to unit. Applying that map to the
feedback output of one source round is pool-equivalent to first mapping
the input and then running the target round. This equation holds at
**every** entry of the specified invariant, for the full pool equality.
Both feedback terms are valid. Yet iterating the two sides gives
different observations.

| Observation of the two loops | Result |
| --- | --- |
| `Ends` and `Covers` | Agree at every admissible entry beside every named environment |
| `DivAt` at a specified environment state | Agrees under the same conditions |
| `Infs` | The source can make infinitely many marked environment moves in the example. The target cannot. |

In the separating environment both loops reach **every** finite
checkpoint and both can diverge at checkpoint zero. For the target,
the choice of run that reaches checkpoint `n` can depend on `n`.
There is no single run that passes them all. Reverse refinement holds
for all four observations.

This refutes deletion of `CTm.KeepsNames` from
[`CEqLab.fixUnif_pool`](../../../Silmaril/SSA/PoolTraces/Comparison/Labels/Thms.lean).
The pure map, validity premises and round equation in
[`Labels.counterexample`](../../../Silmaril/SSA/LocalPoolUniformity/Labels/Thms.lean)
use that rule's actual terms and substitutions. The result also refutes
unrestricted pool uniformity when **every action** of the pool's
machine satisfies `LocalAct`.

## Why locality holds

A resource has a finite ledger indexed by names and two optional,
exclusive natural numbers. The parent owns the counter `i`, the
index of its next allocation. The observer owns the checkpoint `j`.
When both are present, validity requires `j ≤ i`. Pairs of cells at
consecutive indices are checked only when **both** indices are below
`j`. Removing a resource preserves validity.

The real allocation instruction faults without a counter. With a
counter it selects a fresh key, stores a cell at index `i`, returns
the key and increments the counter. Every compatible frame with a
checkpoint has `j ≤ i`. The new cell is outside its checked prefix.
Thus the same fresh outcome is possible in every compatible frame
whose names it avoids. This is the extension clause of I9
(`Machine.LocalAct.move`).

The parent forks a child with just the cell. The child waits at a
blocking node with empty result type. The parent keeps the counter
and the thread handle. The handle's formula is nameless, so the
handle does not disclose the key. The source feeds the key into the
next round. The target feeds back unit.

## Why one round agrees

Either instruction argument allows storing a rank, a well-founded tree
with countably many immediate subtrees. A name argument also allows
storing a link pointing to that name. In the checked prefix a ranked
cell requires a ranked successor at an immediate subtree. A linked
cell accepts a ranked successor or a link pointing back to its own key.

After projection, no result discloses the fresh key. For any **one**
observation witness, including an infinite one, at most countably many
ranks occur in the whole resources along the witness. Choose a new rank
with all of them among its immediate subtrees. Replace the single
private link by this rank. A named environment cannot mention the
fresh key as a successor link. Every ranked successor it supplies
still satisfies the check. The proof tracks the key through the fork,
environment moves and the parent's return. It chooses the replacement
per witness, without any countability assumption on the set of
environment states or a uniform choice across all possible runs.

## Why feedback separates

The observer makes only marked quiet moves from `j` to `j + 1`.
A pool move requires the new part to fit. The source can always
allocate a link, fork, then take that move. Its ledger satisfies the
pair condition at every index. In the target every allocation is
ranked. Allocated cells persist even while a fork is pending.
Infinitely many marks would eventually validate the successor of
each such cell on the same run, contradicting well-founded descent.
The argument allows the observer to lag behind the parent.

With the observer fixed, allocation and fork always have successors.
More generally, at any state reached beside any environment, the
parent can continue without another environment move. Combining this
with finite coverage agreement gives `divAtAgreement`.

## Public API

All names below are in `SSA.LocalPoolUniformity`. The imports start
with `Silmaril.SSA.LocalPoolUniformity`.

| Header | Main declarations |
| --- | --- |
| [Ledger.Thms](../../../Silmaril/SSA/LocalPoolUniformity/Ledger/Thms.lean) | `Checked`, `Admissible`, `admissibleDown`, `admissibleSmul` |
| [Machine.Thms](../../../Silmaril/SSA/LocalPoolUniformity/Machine/Thms.lean) | `w1`, `equivariant`, `noInvent`, `localActions`, `realLocal`, `typedRealLocal`, `realStep` |
| [Thms](../../../Silmaril/SSA/LocalPoolUniformity/Thms.lean) | `hypotheses`, `entriesSupported`, `notKeepsNames`, `square`, `reverseLe`, `notLe`, `finiteAgreement`, `divAtAgreement`, `everyCheckpoint`, `bothDivAt`, `linkedInfs`, `rankedNoInfs` |
| [Labels.Thms](../../../Silmaril/SSA/LocalPoolUniformity/Labels/Thms.lean) | Under `Labels`, the six denotation equations, `pureErase`, `losesName`, the six validity proofs, `roundEq`, `feedbackNe`, `counterexample` |
| [Labels.Revised.Thms](../../../Silmaril/SSA/LocalPoolUniformity/Labels/Revised/Thms.lean) | `Labels.validIff`, `Labels.ceqIff`, `Labels.roundEqRev`, `Labels.feedbackNeRev`, `Labels.notUnif` |

The same simulation and separation proofs work in both modes.
`engine .real` disables ghost operations and is local at every action.
`engine .typed` is exactly `model.Mt` in `EqSem.pool`. Its base
machine and lifted real instructions are local. Its full signature
also contains ghost operations for which we use the standard
persistence theorem. None occurs in these terms.

## Scope and provenance

- The pin is `80df7eaef18731316a51ccf036a32b6eb662b033`. In
  *ssa-v2*, see `notes/concurrent/equations.md` §4.6,
  `lean/SSA/Par/Acts.lean` (I9), `lean/SSA/Thread/PoolEnv.lean`
  (the four observations), `lean/SSA/Conc/Term.lean` (terms and
  denotation) and `lean/SSA/Thread/PoolLoopCong7.lean` (pool equality).
- The [comparison guide](ssa-pool-comparison.md#source-correspondence)
  credits Krishnaswami's later positive proofs and their co-credit to
  Claude Fable 5.2, including the restricted rule at
  `8d5fdbb09a099ed47c9c1ea9c8b8d451248764c4`. The optional
  [revised judgment](ssa-krishnaswami-revised.md) agrees on these
  labels because every formula is precise.
- The [earlier Silmaril counterexample](ssa-pool-uniformity.md) separates
  divergence under persistence. We reuse its public rank, ledger and
  compatibility definitions and adapt its proofs for fresh representatives,
  private keys and countable witnesses. The checkpoint, locality proof,
  analysis of marked runs and typed instance are specific to this extension.
- The typing claim is semantic partial validity (`CValidLab`) of
  intrinsically typed `CTm` syntax. No total correctness, nonblocking,
  fairness, or derivability from a particular specification is assumed.
  The entry assertion requires the counter. This is no claim about
  equality of arrows defined on all parts at empty ownership.
  Divergence agreement is proved for these two loops. The example
  leaves open a general divergence-only transfer theorem under locality.

## Reproduce

Build the public headers from the repository root.

```sh
lake build --wfail +Silmaril.SSA.LocalPoolUniformity.Labels.Thms +Silmaril.SSA.LocalPoolUniformity.Labels.Revised.Thms
```

Save the next two blocks as `LocalExample.lean` and
`RevisedExample.lean` outside the library. Run
`lake env lean -DautoImplicit=false -DwarningAsError=true path/to/LocalExample.lean`
and likewise for the revised example.

```lean
module
import Silmaril.SSA.LocalPoolUniformity.Labels.Thms

open SSA SSA.LocalPoolUniformity
open scoped SSA.ProdAlg

example (a : sig.Act) : (engine .real).LocalAct a := realLocal a

example (n : ℕ) :
    Pool.Covers (engine .real) sem observer {0} (start (Tree.dagger ranked ())) 0 n :=
  (everyCheckpoint .real n).2

example : ¬ Pool.Infs (engine .real) sem observer {0} (start (Tree.dagger ranked ())) 0 :=
  rankedNoInfs .real

example : Pool.DivAt (engine .real) sem observer {0} (start (Tree.dagger ranked ())) 0 0 :=
  (bothDivAt .real).2

open SSA.LocalPoolUniformity.Labels

example : Ref.CEqLab equality (.prod K K)
    (source.ssubst (.pair (.fst .stoup) (erase.ssubst (.snd .stoup)))) (erase.ssubst target) M :=
  roundEq

example : ¬ Ref.CEqLab equality K (.fix exit source) (erase.ssubst (.fix exit target)) M :=
  feedbackNe

#print axioms SSA.LocalPoolUniformity.divAtAgreement
#print axioms SSA.LocalPoolUniformity.Labels.counterexample
```

```lean
module
import Silmaril.SSA.LocalPoolUniformity.Labels.Revised.Thms

open SSA.LocalPoolUniformity.Labels

example : ¬ equalityRev.Unif := notUnif

#print axioms SSA.LocalPoolUniformity.Labels.notUnif
```

Replay each new module through the [kernel driver](../../../tools/compiler-explorer/Replay.lean)
over its compiled imports.

```sh
git ls-files 'Silmaril/SSA/LocalPoolUniformity/*.lean' 'Silmaril/Proofs/SSA/LocalPoolUniformity/*.lean' |
  sed -e 's/\.lean$//' -e 's|/|.|g' |
  LEAN_NUM_THREADS=1 lake env xargs -I% env SILMARIL_REPLAY_MODULE=% lean tools/compiler-explorer/Replay.lean
```
