# Which outer laws matter for Neel Krishnaswami’s threaded S8?

**The eleven thread exchanges do not suffice.** On the standard heap,
the two partially typed scheduler layouts from the
[inner separation](ssa-heap-cycles.md) still cannot be equated at any
inhabited input if the only extra laws allowed are exchanges.
Any sufficient set of outer laws must contain at least one of
`forkJoin`, `forkFirst`, `newlockDestroy` or `acquireRelease`.

This is a necessary condition. **The unrestricted outer question for
two partial typings remains open.** Each of the four laws alone already
invalidates the separating test on an inhabited, typed equation.
[One total typing](ssa-heap-total.md) instead suffices for full λ_lab
equality to lift under either flag, with all original promises preserved.

Neel Krishnaswami wrote *ssa-v2*, its notes, calculi and original proofs.
The pin is `80df7eaef18731316a51ccf036a32b6eb662b033`. See the
[attribution and third-party notices](../../../NOTICES/KrishnaswamiSSA/README.md).
These are new Silmaril results for `notes/concurrent/theorems.md` §6.1
and the outer law schemas of `notes/concurrent/equations.md` §4.12.
The pinned calculus and the earlier heap test are unchanged.

## Selecting laws within the original calculus

Use the [public header](../../../Silmaril/SSA/RestrictiveExits/Outer/Thms.lean)
in `Silmaril.SSA.RestrictiveExits.Outer`. The
[definitions](../../../Silmaril/SSA/RestrictiveExits/Outer/Defs.lean)
use the pinned judgment `CJudg`. Its Boolean flag distinguishes inner
(`false`) and outer (`true`) equations. The pinned `CRule.law` tag
covers **every** law. Disabling that single rule would also remove heap,
ghost and effect laws.

Instead, Krishnaswami’s `derive_rule_set` generates `Law` and `LawOn`
from the constructors of `CLaw`. A predicate `A : Law → Prop` selects
additional outer schemas. `Der Sg E Ax A j` includes all pinned
typings and inner equations, all original non-law steps via `CStep`,
and the selected outer laws with their pinned side conditions and
both endpoint typings. Intermediate terms can use any constructors.
In particular a thread or lock congruence can enclose a rewrite.

| Declaration | Guarantee for arbitrary threaded signatures and theories |
| --- | --- |
| `Der.pinned` | Erase the selection to derive the identical pinned judgment. |
| `all_iff` | Selecting every schema recovers exactly `CDer`, including the outer flag. |
| `none_iff` | With no extra laws the outer flag gives exactly the pinned inner equations. |
| `fixed_iff` | All typings and inner equations are unchanged for any selection. |
| `Der.close`, `Der.mono` | Apply the original non-law rules or enlarge the selection. |

On the standard `sig`, `thr`, `specs`, `eff` and `ax`, use any
infinite name type with decidable equality. The selection `exchanges`
keeps `forkFork`, `forkPast`, `joinJoin`, `acquireAcquire` and all
seven `detach` exchanges. Its derivable equations lie **strictly**
between the two pinned flags.

## Separations

| Declaration | Result |
| --- | --- |
| `separate`, `equation_iff_empty` | The scheduler equation with the outer flag and exchanges holds exactly for the empty set of input resources. The latter result works for any smaller selection. |
| `needs_cancellation` | At an inhabited input any selection deriving that equation contains at least one of the four cancellations. |
| `below_exchanges_iff` | Every outer equation of a selection is derivable with exchanges iff it allows none of the four cancellations. |
| `detach_newlock` | A typed exchange that has no pinned inner derivation. |
| `fork_join`, `fork_first`, `newlock_destroy`, `acquire_release` | Four equations, each derivable with its named law alone added to the inner theory. None has an exchange derivation. |

The scheduler has no ordinary exits. One layout has a single live
entry that loops after every choice. The other adds a dead entry.
Pure uniformity gives `Uniform.Scheduler.dead_entry`. Both have
partial grade `Fx.none` even at `emp`, which contains the empty
resource. The test marks only the first layout. These results concern
derivability. They imply no observable difference between executions
of the two layouts.

The strict inclusion witnesses are [small returning programs](../../../Silmaril/SSA/RestrictiveExits/Outer/Witnesses.lean).
All continuations jump with unit. They use the empty invariant at
level zero. For the closed fork and lock creation examples the input
is equivalent to `emp`. Whole-lock cancellation starts with an
obligation token with an empty lock set and a full lock share.
The exchange starts with a handle for the empty invariant.

## Why the proof stops at cancellation

The [test](ssa-heap-cycles.md#how-the-separation-works) treats each
thread operation as a mark with no finite return. Ten exchanges start
with a thread operation on both sides. In `forkPast` an independent
region moves before the fork. Its total typing on its own frame
ensures that it either marks or reaches the fork on some finite path.
Every such return is followed by a mark. Thus both sides give the
same test answer. Non-law equational rules preserve the test,
including uniqueness on a well-founded variant.

Each cancellation witness starts with a thread operation and reduces
to one or more ordinary jumps. The jumps cannot mark. This proves the
exact inclusion criterion by testing the four possible extra schemas.
In the other direction, standard **inner** soundness compares thread
trees. With the inert environment, the first thread nodes of equal
trees must have identical kinds. Detaching a handle and creating a
lock in opposite orders violate that requirement.

The inclusion criterion concerns **all** threaded equations. It does
not say that any single cancellation suffices for the **real** scheduler
equation, or that the four cancellations are independent of one
another. A test sound for the full outer theory must also respect
lock cancellation and execution of a joined child. This test
provably fails both requirements. Failure of this method is no
claim of undecidability.

## Source correspondence and checks

| [Proof modules](../../../Silmaril/Proofs/SSA/RestrictiveExits/Outer) | Material under `lean/SSA/` |
| --- | --- |
| `Selection`, `Structural` | `Conc/{Rules,MetaRules,Eq,EqLaw}` |
| `Exchange`, `Separate` | `Conc/EqLaw`, `Lab/Fix`, `Std/{Specs,Eff}` |
| `Locks`, `Forks`, `Boundary` | `Conc/{Model,Rules,EqLaw}`, `Std/{Fml,Thr}` |
| `Strict` | `Std/EqTEqEff`, `Thread/{TEq,Cut}`, `Par/RelNom` |

The [standalone client](../../../Silmaril/SSA/RestrictiveExits/Outer/Examples.lean)
checks both strict inclusions, the actual same-grade scheduler pair,
the necessary condition and the positive result for total code.

```sh
t=Silmaril.SSA.RestrictiveExits.Outer.Examples
lake --wfail build +$t
cp Silmaril/SSA/RestrictiveExits/Outer/Examples.lean /tmp/OuterHeap.lean
echo '#print axioms Silmaril.SSA.RestrictiveExits.Outer.below_exchanges_iff' >> /tmp/OuterHeap.lean
lake env lean -DwarningAsError=true -DautoImplicit=false /tmp/OuterHeap.lean
lake env leanchecker --fresh "$t"
make check CHECK_TARGETS="+$t"
```
