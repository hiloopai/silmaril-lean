# Hidden names and infinite paths in SC loop uniformity

**Neel Krishnaswami**, [*ssa-v2*][notice], `notes/concurrent/equations.md`
§4.6 and `notes/concurrent/refinement.md` §§4.3, 4.12–4.13 at
`2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. The [designated calculus][release],
[pool system][system] and [thread laws][rules] are his. The results here
are independent extensions of [standard-heap uniformity][previous].

**Two threaded fragments admit uniformity without a decreasing variant.**
One remembers a fixed ghost value. The other can discard a different
fresh name on every backedge. Both give witnesses for autonomous
divergence and for individual infinite marked runs.

For the [general forward implication][previous],
[the private-name criterion](uniform-swap.md) settles autonomous
divergence and reduces the remaining marked-run test to a single swap.
A proof of the projected round gives coherent paths for **that round**. Its backedge
reports only the image of the source entry. The next source continuation
may need names missing from this image and the returned part. Per-round
witnesses alone supply no compatible choice of those continuations.
Neither the positive results nor the negative tests below refute the
unrestricted rule on the standard heap.

## From a square to feedback

In `SSA.Designated.SC.Std.UniformReserve`, [`Fixed A`][fixed] uses
`specs A`, `eff A` and `ax A`. It excludes only unrestricted *outer*
`fixUnif`. Write `t`, `t'` for the bodies, `h` for the pure map from
`M` to `M'`, and `s` for the common exit. The outer square runs `t`
and maps its backedge on the left. It maps the input and runs `t'`
on the right. Each criterion takes a derivation of this square.

| Additional evidence | What follows |
| --- | --- |
| [`Indexed M h V`][index] and partial typings for the exit, map, target and source in the ghost context | [`feedback`][std] derives the **outer loop equation** in `Fixed A`. The fibers of `V` refine and cover `M`. The map keeps names relative to the ghost, and the source preserves the same fiber on every backedge. [`derive`][derive] weakens the square, applies `fixUnifN`, then hides the ghost by `eqExLab`. The generic proof needs substitution-closed axioms. |
| [`Onto h M M'`][onto], a typed intermediate body `u` on `M'`, an inner square to `u` and partial typings of the exit, source and map | [`feedback_via`][via] proves **pool equality** of the loops. Inner uniformity compares the source loop to the mapped loop of `u`. The two squares compare `u` and `t'` after precomposition. `cancel` recovers the comparison on all of `M'`. Pool congruence then compares their loops. |

`Onto` requires a preimage for each target entry **at the same part and
obligation**. Its names need not be known at the target. `cancel` adds
them temporarily, uses the return of `h`, then applies `RelAt.forget` to
trees supported without them. No equivariant choice of a section is
required. The second criterion gives no restricted syntactic derivation
of the loop equation.

## What the witnesses preserve

Use [`histories`][std] on any fixed outer label proof, including
`feedback`, or `histories_of_pool` on `feedback_via`. Both directions
hold at every satisfying entry and part, for every finite known set
covering their names and the value environment, with the original
`Start`, `StopOk` and `Fits`. There is no fairness assumption.

In `SSA.Pool.PoolTraces.History`, [`shows_iff_coherent`][orbit]
characterizes the four observation tests over **all** such starts.

- `Inclusion.finite` reuses [literal finite histories][history].
  `divAt` matches the complete finite observer word and final observer
  state, with autonomous divergence there. The diverging pool can
  reach bottom or keep taking steps.
- `Inclusion.marked` matches each [`Marked` path][path] to one target
  path. A checkpoint includes the actual pool, observer and known set.
  Adjacent checkpoints are connected by a run ending in a marked
  observer move. [`inf_iff_marked`][linked] proves equivalence to `Infs`.
- [`Matches.consistent`][linked] gives a strictly increasing, cofinal
  sequence of source checkpoints. At each target checkpoint one finite
  permutation fixing the initial names matches the **entire word** and
  still realizes every earlier match. Events include both observer
  states, names made, labels and marks. The extra names learned by each
  move and the internal pool steps are outside the word.

The proof tests the chosen source path with a named observer. It records
the past and marks only at source histories up to renaming. One application
of the infinite observation yields one infinite run of this observer.
Projecting its checkpoints gives the matching run. The proof never
assembles unrelated finite witnesses. It allows different permutations
at different cuts, and does not assert a single global permutation,
literal infinite freshness, stepwise bisimulation of the compared pools
or preservation of the separate joint-deadlock test.

## Two standard-heap tests

Both maps forget the input and return unit. Both squares use
[`forkSkip_eq`][fork], derived from Krishnaswami’s `CLaw.forkJoin` and
beta laws. The child takes and returns the empty part. Neither loop
reads or writes a cell.

| Test | Positive and negative evidence |
| --- | --- |
| [`Repeat`][repeat] passes the same location back | `indexed`, `stable`, `square`, `loop`. Direct `KeepsNames` fails. `notInner` and `needsLaw` exclude inner proofs and proofs without outer law steps because the first segments end at a fork and a return. |
| [`Fresh`][fresh] passes the newly joined child ID back | `inner` goes to a unit loop body that still forks and joins. `square` and `poolLoop` compare with silent feedback. `notInner` excludes an inner proof of the actual square. `freshPost` forces **every** fresh ID into the postcondition on the empty part. `noIndex` rules out a preserved ghost fiber for every indexed cover. `noVariant` excludes any well-founded source variant admitting even one empty input. |

[`Repeat.infiniteSteps`][execution] gives one infinite sequence of
fork, stop and join triples, restoring the parent each time with
strictly more known names. `Fresh.sameLoop` identifies the two source
trees by bisimulation. Each target starts at bottom. This closed
execution witnesses autonomous divergence. Marks belong to the
observer and the still observer makes none.

## Reproduce

Save the Lean block as `Client.lean` in a temporary directory. Set
`d` to its absolute path and run from the project root.

```sh
p=Silmaril.SSA.Refinement.UniformReserve
make check CHECK_TARGETS="+$p.Fresh.Thms +$p.Execution.Thms"
lake env lean -R "$d" -DwarningAsError=true -o "$d/Client.olean" "$d/Client.lean"
lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" leanchecker --fresh Client' sh "$d"
```

```lean
module
import Silmaril.SSA.Refinement.UniformReserve.Fresh.Thms
import Silmaril.SSA.Refinement.UniformReserve.Execution.Thms

namespace SSA.Designated.SC.Std.UniformReserve
open _root_.SSA.Std _root_.SSA.Designated.Ref
open Nom Pool SepAlg
open scoped Pointwise ProdAlg

namespace Repeat
example : Fixed ℕ (.eqLab true K loopL loopR M) := loop
example : system.Div ({0, 1}, parent 0 1, .unit) := sourceDiv 0 1 _
end Repeat

namespace Fresh
example : Fixed ℕ (.eqLab true (.prod K K) left right M) := square
example : ¬ CDer (specs ℕ) (eff ℕ) (ax ℕ) (.eqLab false (.prod K K) left right M) := notInner
example (x : ℕ) : loopL.den () x = Repeat.loopL.den () x := sameLoop x x

example {x : (model ℕ).lab key} {q : LPart ℕ (Heap ℕ) (thr ℕ).Fml} {D : Finset ℕ}
    (known : supp (𝔸 := ℕ) () ∪ supp x ⊆ D)
    {E : Pool.Env ℕ (Heap ℕ) (thr ℕ).Fml ((model ℕ).lab ForgetLocation.void)}
    [MulAction (FinPerm ℕ) E.Q] {y : E.Q} {t : ℕ} {T : Tbl ℕ (Heap ℕ) (thr ℕ).Fml}
    (start : Start E D T t q.1 none y)
    (fit : Fits (thr ℕ).sem (Cfg.one T t (loopL.den () x) q.1 none) (E.part y)) :
    PoolTraces.History.MarkedInclusion (model ℕ).Mt (thr ℕ).sem E D
      (Cfg.one T t (loopL.den () x) q.1 none) (Cfg.one T t (loopR.den () x) q.1 none) y :=
  (histories_of_pool poolLoop (γ := ()) (q := q) trivial known start.part start (by simp [StopOk]) fit).1.marked
end Fresh

end SSA.Designated.SC.Std.UniformReserve
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[release]: ../krishnaswami-designations.md
[system]: ../../../../Silmaril/SSA/Krishnaswami/Thread/PoolEnv/Defs.lean
[rules]: ../../../../Silmaril/SSA/KrishnaswamiDesignations/Conc/Rules/Thms.lean
[previous]: uniform-derivations.md
[fixed]: ../../../../Silmaril/SSA/Refinement/UniformReserve/Standard/Defs.lean
[index]: ../../../../Silmaril/SSA/Refinement/UniformReserve/Index/Defs.lean
[derive]: ../../../../Silmaril/SSA/Refinement/UniformReserve/Index/Thms.lean
[std]: ../../../../Silmaril/SSA/Refinement/UniformReserve/Standard/Thms.lean
[onto]: ../../../../Silmaril/SSA/Refinement/UniformReserve/Image/Defs.lean
[via]: ../../../../Silmaril/SSA/Refinement/UniformReserve/Image/Thms.lean
[path]: ../../../../Silmaril/SSA/Refinement/UniformReserve/History/Defs.lean
[linked]: ../../../../Silmaril/SSA/Refinement/UniformReserve/History/Thms.lean
[orbit]: ../../../../Silmaril/SSA/Refinement/UniformReserve/Orbit/Thms.lean
[history]: ../../../../Silmaril/SSA/PoolTraces/History/Thms.lean
[fork]: ../../../../Silmaril/SSA/Refinement/UniformReserve/Fork/Thms.lean
[repeat]: ../../../../Silmaril/SSA/Refinement/UniformReserve/Repeat/Thms.lean
[execution]: ../../../../Silmaril/SSA/Refinement/UniformReserve/Execution/Thms.lean
[fresh]: ../../../../Silmaril/SSA/Refinement/UniformReserve/Fresh/Thms.lean
