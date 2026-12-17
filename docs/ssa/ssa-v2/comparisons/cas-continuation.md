# When can a continuation tell CAS choice from primitive choice?

**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/ra/cas.md` §6 at
`e12336bd2bf1086fc0c25a4b0fdf748215ba19a5`, poses the equation between
`flip_cas` and `flip`. See the [source terms and closed calculation](cas-choice.md)
and [original pin and credits][notice]. The results here are new Silmaril
proofs about his frozen atomic release/acquire (RA) machine and indexed
source language. The calculus and its rules are unchanged.

**The programs agree after return-history erasure in every main-thread
position of a literal closed region hole.** This holds from arbitrary
physical memory and view, with the continuation installed *before*
scheduling. The continuation can start threads, use locks, allocate,
perform atomic and ghost operations, fault or diverge. For a surrounding
fork, see the [typed child comparison](cas-child.md) on framed inputs.

The [resource derivations](cas-choice-typing.md) type both endpoints and
the context that separates full histories.

## Observation

Import [`Silmaril.SSA.CASContinuation.Thms`][api]. The names below are
in `SSA.CASContinuation`. For a pool and its views `c` and physical memory
`m`, [`observed c m`][defs] applies the return map of
[`Over.CtxEq`][ctxeq] to `outR (CASChoice.machine A) c m`.

| Run | Observation |
| --- | --- |
| At least one fault | Outer `none`, masking the entire outcome set |
| Exit, with no possible fault | `some (νB. (x, erase m'))` in the set. Retain the result, all allocated addresses and their last values, modulo the model's restriction of private names. |
| Possible divergence, with no possible fault | Inner `none` in the set |
| Possible deadlock | Recorded separately. It has no marker in `outR`. |

[`Same`][defs] compares all four components independently. In particular
it compares the returning observations even if another run faults.
`Same.observed` gives equality with the masking convention above.
These are sets of possible outcomes. They do not compare traces, costs,
probabilities or literal choices of private names.

There are three distinct operations here. `Tree.forget` removes logical
thread annotations for scheduling. `(RAV.over A).eraseRun` projects
**final memory** to a heap. Ghost-code erasure would delete instructions
from the tree. The proofs keep ghost instructions and their checks on
the original [`Atomic.machW`][stage]. Using the heap projection does not
require an `Over` for fractional atomic resources.

## Choosing a theorem

| Input | Result |
| --- | --- |
| [Source context][source] `C` | `flipCas_context V m C h` or `number_context V m C h`, where `h : ¬ InChild _ _ C`. Use `.observed`, `.returns`, `.faults`, `.diverges` or `.deadlocks`. |
| [Scheduler continuation][bind] `K` | `flipCas_bind`, `number_bind` need only `Captures D K` for a finite set `D`. The result type can change. `choice_bind` allows any equivariant pure function of the winning numeral. |
| [Arbitrary pool][api] after cleanup | `after_cas` compares a restart at the actual exit view and memory with a restart at the original view and memory. `garbage` handles differences in the views of active threads, free locks and every published message. |
| Prior [physical counterexample](cas-choice.md#why-this-does-not-give-a-syntactic-equation) | `publish_same` proves agreement after outcome erasure in the very same source context. `CASChoice.publish_ne` still distinguishes physical histories. |

The numeric pair `number`, `pick` uses the original signature. The
Boolean pair `flipCas`, `primitive (tested A)` adds the pure test for 1.
Both use the actual allocation, two forks, two CAS operations, joins,
unshare and free on the CAS side.

[`Context`][sourcedefs] is Krishnaswami's [`CCtx`][ctx] with empty
value contexts on both sides and arbitrary final label type.
`classify` proves that either a fork places the hole in its child or
one closed label denotes the continuation for **every** filling.
A binder extending the value context cannot lead to this literal
empty-context hole. A closed pure thread or lock name is impossible
by equivariance. The remaining stoup lets compose by associativity
of tree bind. This explains the scope of the main-thread result.
It does not classify open holes under weakening or general semantic
programs with holes.

## Why name reuse is harmless here

1. [`CASWinners.Flip.isolated`][prefix] proves well-founded progress
   until the return with empty child and lock registries, including
   their views. A [cut and splice argument][cut] matches that prefix
   inside a single run with a continuation. Stops never invoke it.
2. After cleanup, the only extra timestamp points to a freed address.
   [`MemEq G`][defs] requires no allocated cell in the finite set
   `G`. Elsewhere it matches **all** timestamps, gaps and values.
   Views agree outside `G`. A pointer to an address in `G` can still
   occur as a value. The [action proof][actions] preserves these
   equalities under publication, reads of older entries, gap tests,
   joins and lock transfers. Ghost operations see equal erased heaps.
3. [Krishnaswami's nominal run laws][nom] let the next fresh step
   avoid the other configuration and `G`. For exits this preserves
   the restricted outcome. For divergence the choice is renewed
   coinductively. The scheduler has no new reservation or fairness rule.
4. [`Returns.support`][api] bounds the **free** names of the tail's
   outcome by its initial configuration. Choose the prefix names
   away from both possible tail configurations at the original view.
   A former child ID can occur again under a tail binder. Even then
   the [additional prefix restriction][comparison] changes nothing.

## Where the proof stops

The [boundary client][boundary] checks that a fresh allocation can
choose a particular address at the zero view and cannot choose it
at a positive timestamp for that address. This difference disappears
in the run comparison. It also checks an address-independent ghost
guard whose unit step is possible exactly when the heap is nonempty.
While the private cell is **live**, an extra cell can therefore enable
a raw ghost step. This is a single-action obstruction to extending the
dead-address simulation verbatim. It supplies no well-typed separating
context, and a fault on another schedule can mask returns in `outR`.

A general contextual proof would have to match sibling interleavings
during the live interval and justify every concurrent ghost observation
from the sibling's own resources, or use a separate ghost-erasure
theorem with its safety hypotheses. The present source theorem applies
regardless of resource typings in the positions it covers. It does
not derive endpoint typings, a syntactic equation, or equivalence for
all valid semantic contexts. [`CASChoice.no_over`][physical] explains
why the existing SC-to-RA adequacy theorem cannot simply be applied
to fractional atomic states and bare physical memories.

## Reproduce

The [source client][client] uses the original atomic interpretation,
compares the two observations of `publish`, and supplies a continuation
with a captured address and a divergent branch.

```sh
set -e
api=Silmaril.SSA.CASContinuation.Thms
inst=Silmaril.SSA.KrishnaswamiStageSound.RA.Atomic.StageInst.Thms
make check CHECK_TARGETS="+$api +Silmaril.SSA.CASChoice.Thms +Silmaril.SSA.CASWinners.Thms +$inst"
for f in tests/ssa/cas-continuation/*.lean tests/ssa/cas-choice/*.lean tests/ssa/cas-winners/Pool.lean
do
  lake env lean -DautoImplicit=false -DwarningAsError=true "$f"
done
lake env leanchecker --fresh "$api"
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../../Silmaril/SSA/CASContinuation/Thms.lean
[defs]: ../../../../Silmaril/SSA/CASContinuation/Defs.lean
[bind]: ../../../../Silmaril/SSA/CASContinuation/Bind/Thms.lean
[source]: ../../../../Silmaril/SSA/CASContinuation/Source/Thms.lean
[sourcedefs]: ../../../../Silmaril/SSA/CASContinuation/Source/Defs.lean
[ctx]: ../../../../Silmaril/SSA/KrishnaswamiDesignations/Conc/Ctx/Thms.lean
[ctxeq]: ../../../../Silmaril/SSA/KrishnaswamiDec16/RA/PoolAdequacy/Defs.lean
[stage]: ../../../../Silmaril/SSA/KrishnaswamiGuarded/RA/Atomic/GhostStage/Defs.lean
[prefix]: ../../../../Silmaril/SSA/CASWinners/Flip/Thms.lean
[cut]: ../../../../Silmaril/Proofs/SSA/CASContinuation/Cut.lean
[actions]: ../../../../Silmaril/Proofs/SSA/CASContinuation/Actions.lean
[nom]: ../../../../Silmaril/SSA/Krishnaswami9BA/RA/SchedNom/Thms.lean
[comparison]: ../../../../Silmaril/Proofs/SSA/CASContinuation/Choice.lean
[physical]: ../../../../Silmaril/SSA/CASChoice/Context/Thms.lean
[client]: ../../../../tests/ssa/cas-continuation/Choice.lean
[boundary]: ../../../../tests/ssa/cas-continuation/Boundary.lean
