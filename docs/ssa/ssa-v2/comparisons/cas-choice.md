# Is the two-CAS program equivalent to primitive choice?

**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/ra/cas.md` §6 at
`e12336bd2bf1086fc0c25a4b0fdf748215ba19a5`, gives the program and
leaves its equation with `flip` open pending a notion of equality
for atomic code. See the [original pin and credits][notice].
The source terms, proofs and counterexample below are new to
Silmaril. They use his frozen release/acquire (RA) scheduler.

**Yes for closed outcomes.** From every initial memory and view, both
programs can return either bit, restore the entire physical memory and
have no fault, deadlock or divergence. **No for substitution in all
contexts observing physical histories.** One subsequent allocation
can make the two outcomes different.

**Yes after return-history erasure in main-thread contexts.** The
[continuation theorem](cas-continuation.md) covers any finitely
supported continuation and classifies the positions of literal
closed holes in the source syntax. It includes the same allocation
context used below.

Import [`Silmaril.SSA.CASChoice.Thms`][api]. Names below are in
`SSA.CASChoice` unless qualified.

## Which programs run?

[The source terms][source] are closed regions of Krishnaswami's
`Designated.Ref.CTm`. The body of `flipCas` does the following.

1. Allocate a fresh atomic cell at 0.
2. Fork a child for `cas(l, 0, 1)` and one for `cas(l, 0, 2)`.
   Each fork names the same half token as entry and exit resource.
   The children ignore the CAS replies and return unit.
3. Join the first child, then the second. Unshare, free, then return
   the test of the value **returned by unshare** against 1.

The [frozen pure signature][sig] has numerals and pointers. It lacks
the test in the prose. There are two ways to use the result.

| Source pair | Signature and observation |
| --- | --- |
| `number`, `pick` | Unchanged atomic signature and `iThr`. Return the number or use primitive `flip` to choose 1 or 2. |
| `flipCas`, `primitive (tested A)` | Add one equivariant **pure** operation `isOne`. True is left unit, false is right unit. All actions, their replies, the thread formulas and the RA machine are unchanged. |

The program uses the family code `.counter`. Family application is
a parameter of the operation **specification**. The [protocol client][protocol]
checks the allocation side condition with constant `emp` on all values,
as in §6. Krishnaswami's default `Counting.iapp` also gives `emp` on
every numeral, but gives `bot` on names. Neither application is read
by the physical machine.

The [denotation lemmas][den] compute `Tree.forget (r.den .unit)`.
Forgetting removes the thread annotations, retaining every operation,
fork, join and child stop. `related` uses the injective inclusion into
the [stage with ghost operations][stage]. The [pool relabelling
theorems][relab] apply in both directions. In particular `cas_run`
preserves the **exact** tuple of private names, returned bit, final
main view and memory when transferring the [nine-step calculation](cas-winners.md).
It does not identify the two programs' traces.

## What is equal?

| Observation | [Run theorems][runs] and [framed triples][triples] |
| --- | --- |
| Closed [`outR`][out] | `flipCas_eq_flip` and `number_eq_pick`. The exact set is `choices id m` or `choices toNum m`. |
| Completion | `cas_possible` constructs either exit. `both_total` and `numeric_total` also rule out deadlock, which `outR` omits. No fairness hypothesis. |
| Exit with main view | `cas_clean` restores memory and changes the view at exactly one fresh, private location. `flip_run` leaves the view unchanged. `view_outcomes_disjoint` separates all pairs of exits even under nominal restriction. |
| [`RPoolTripleTotalV`][tripledef] | `triples_iff` gives equivalence for any precondition and a `FiniteView` postcondition. `upward` transfers every view-monotone postcondition from primitive choice to the CAS program. |

In `outR`, a returning observation is `νB. (bit, memory)`. The bit
has empty support and all names of `B` avoid the restored memory.
So this observation equals `ν∅. (bit, memory)`. The [frame proof][frame]
bounds the timestamps of every thread and every publication on the
temporary cell outside that cell. Together with growth of the main
view, this gives the exact point update. There is no premise on the
histories in the incoming frame.

The triple keeps the exit view and quantifies over every compatible
frame and every finite set of names to avoid. By `representative`,
renaming the private names preserves the bit, memory and input view
and moves the extra timestamp with its private name. A `FiniteView`
postcondition can determine its truth by inspecting finitely many
timestamps for a given bit, view and owned memory. Rename away from
these coordinates too. This includes every postcondition independent
of the view. Conversely, “some timestamp is positive” is monotone
and invariant under renaming. `separates` proves it for CAS and
refutes it for primitive choice from the zero view.

## Why this does not give a syntactic equation

The [one-hole source context][context] `publish` runs the hole,
allocates an ordinary cell at 0 and returns the bit, leaving that
cell allocated. Start with empty memory and the zero view. The new
cell's publication records its own positive timestamp. After CAS
it also records a positive timestamp at a **different**, freed
location. No permutation makes these histories equal.

[`publish_unmatched`][cx] constructs such a returning run for either
bit and excludes every primitive exit. `publish_ne` proves unequal
physical `outR`. The schedule replay uses
[`SSA.CASWinners.Flip.continue_reaches`][replay]. This example uses
the actual `CCtx.plug` and makes no assumption about a context typing
derivation. The distinction is in the physical histories.

Krishnaswami's [RA contextual adequacy][adequacy] uses
[`Over.CtxEq`][ctxeq], which quantifies over valid programs with holes
and erases histories on return. The history distinction above does
**not** refute that coarser observation. Moreover, [`no_over`][cx]
proves that **no** [`Over`][over] connects the stage's logical
`Atomic.StW A Fam` to bare physical `Mem A` for an inhabited
family type. A half token joins with itself. A lift reflecting that
join must be empty because physical history cells are exclusive,
contradicting recovery of the half token by erasure. The argument
does not rule out a relation using a richer resource algebra.

These are operational theorems. They require neither an axiom for
the equation nor endpoint derivations. They establish the physical
empty-to-empty total triple. Deriving a resource typing for both
forks and joins, proving contextual equivalence for child holes and
general semantic contexts in an appropriate atomic model, and deriving the equation in the
calculus are distinct obligations. See the [caller rules](cas-stage.md)
and the separate [whole-token visibility result](atomic-visibility.md).

## Reproduce

The [choice client][client] uses the source denotations directly,
checks the empty-to-empty triple and a single-coordinate test, and
refutes substitution for physical outcomes.

```sh
set -e
api=Silmaril.SSA.CASChoice.Thms
inst=Silmaril.SSA.KrishnaswamiStageSound.RA.Atomic.StageInst.Thms
make check CHECK_TARGETS="+$api +Silmaril.SSA.CASWinners.Thms +$inst"
for name in Choice Protocol Audit
do
  lake env lean -DautoImplicit=false -DwarningAsError=true "tests/ssa/cas-choice/$name.lean"
done
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/cas-winners/Pool.lean
lake env leanchecker --fresh "$api"
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../../Silmaril/SSA/CASChoice/Thms.lean
[source]: ../../../../Silmaril/SSA/CASChoice/Defs.lean
[sig]: ../../../../Silmaril/SSA/Krishnaswami/Std/Sig/Thms.lean
[den]: ../../../../Silmaril/SSA/CASChoice/Denotation/Thms.lean
[stage]: ../../../../Silmaril/SSA/KrishnaswamiGuarded/RA/Atomic/GhostStage/Defs.lean
[relab]: ../../../../Silmaril/SSA/KrishnaswamiRuns/RA/RelabelPool/Thms.lean
[runs]: ../../../../Silmaril/SSA/CASChoice/Runs/Thms.lean
[triples]: ../../../../Silmaril/SSA/CASChoice/Triples/Thms.lean
[out]: ../../../../Silmaril/SSA/KrishnaswamiDec16/RA/Sched/Defs.lean
[tripledef]: ../../../../Silmaril/SSA/KrishnaswamiRuns/RA/RelabelPool/Defs.lean
[frame]: ../../../../Silmaril/Proofs/SSA/CASWinners/Flip/Outside.lean
[context]: ../../../../Silmaril/SSA/CASChoice/Context/Defs.lean
[cx]: ../../../../Silmaril/SSA/CASChoice/Context/Thms.lean
[replay]: ../../../../Silmaril/SSA/CASWinners/Flip/Thms.lean
[adequacy]: ../../../../Silmaril/SSA/KrishnaswamiPoolLawsR/RA/Adequacy/Thms.lean
[ctxeq]: ../../../../Silmaril/SSA/KrishnaswamiDec16/RA/PoolAdequacy/Defs.lean
[over]: ../../../../Silmaril/SSA/KrishnaswamiDec16/RA/Over/Defs.lean
[protocol]: ../../../../tests/ssa/cas-choice/Protocol.lean
[client]: ../../../../tests/ssa/cas-choice/Choice.lean
