# When can a loop forget a fresh name?

**Joining the source body’s children before return suffices for outer
uniformity on the standard heap.** The children can themselves fork and
loop. The backedge can lose fresh names. The exit and the compared body
need no join discipline. With live descendants, a more general test
checks which names the continuation and its surroundings share.

**Neel Krishnaswami**, [*ssa-v2*][credit], `notes/concurrent/equations.md`
§4.6, `refinement.md` §4.14 and `ghost.md` on `fix-unif` and `fix-sim`,
at `4173ea21042244647d00d42c434f76529d35dc65`. These independent proofs
use his SC semantics and [revised law table][rules]. They extend the
[reduction to delay bounds][delay]. All the loop equations below use
mutual refinement on runs, including possible joint deadlock.

## Applying the rule

Let `h` be pure, with value map `τ`. The square compares two programs
at each admitted input. One runs the source body `t` and maps its
backedge by `h`. The other maps its input by `h` and runs `t'`.
The conclusion compares `fix s t` with `h.ssubst (fix s t')`.

| Entry point | Premises and result |
| --- | --- |
| [`SSA.RunOrder.SC.Std.fixUnif_of_joined`][std] | Four derivable partial typings, purity, a square derived without unrestricted outer `fixUnif`, and `Joined ∅ (t.den γ x)` at every input. Gives the equation for any common typed exit `s`. |
| [`fixUnif_of_markedCuts`, `sound_of_markedCuts`][std] | Use the source test below. If it holds for all enabled derivable instances in a rule set, every derivation in that set is sound, including nested uses of the rule. |
| [`SSA.Designated.Ref.UniformSwap.feedback_of_markedCuts`][typed] | Semantic typings and square, equivariance, no invention of names, W1, local actions and finite branching modulo renaming for autonomous divergence. `feedback_of_exitCuts` instead tests the body with the exit attached. |
| [`SSA.Pool.UniformSwap.infs_of_checkpoints`][marks] | The forward inclusion for infinitely marked runs uses just the [one-way square][square] with its safety and nominal hypotheses, a fitting named start and the source test. It requires no finite branching. |

The typed proof first takes the identity exit and composes with `s` using
congruence on runs. [`feedback_stuck` and `feedback_iff_pool`][dead]
use the run square in **both** directions to track reachable stuck
states. Projecting the square to the historical observations alone
would lose this argument. The historical two-acquisition axiom is
absent from the revised table.

## The source test

[`Joined`][tree] follows all replies to every finite depth. Record a
fresh child on the parent branch, start the child with an empty set,
and erase a child on join. Return and stop require an empty set.
Detach never discharges a join. [The local rules][joined] include
bind, finite rounds and unrestricted iteration. In the [pool proof][family]
each live non-root thread has a token and a live parent of smaller
generation. A join cannot succeed while the child is live. Thus
`joined_out` proves that the entire local pool is empty at root return,
even if the observer interleaves arbitrary legal moves. Divergence
and blocking are allowed.

More generally, [`Checkpoints`][cut] asks for arbitrarily large batch
lengths at **each** fitting source start and named observer. At such
a length, consider **every** finite execution of that many rounds
with a mark and a backedge result `(x, r)` in the parent outbox.
Either the pool has drained or the following separation holds.

* Choose finite supports for the source continuation and for the
  surrounding state. The latter includes the observer, the whole
  pool, tables, tokens and resources, deleting only the parent result.
* Their intersection must lie in the initial known names, the
  support of `τ x` or the support of the returned part `r`.

[The observer][progress] pauses before consuming feedback, remembering
whether a real mark has occurred. If no feedback is needed, the
all-observers square transfers the infinite test directly. Otherwise
the proof chooses a sufficiently long batch to get past a mark.
At an [empty pool][endpoint] it transfers the exact projected terminal
configuration and resumes with the original source input. With
separation it [renames][marks] the continuation using a finite reserve
disjoint from the prefix, leaving the surrounding state fixed.
Either way the next comparison starts **after a target mark**, with
an infinite source suffix still available. Repeating this step yields
one infinitely marked run. No bound, fixed infinite reserve, fairness
or decreasing loop variant is assumed.

## Limits of the separation argument

For arbitrary semantic squares, [tracking shared names up to the first
exposure](observer-contact.md) permits overlap at feedback and accounts
for an observer or a pool that later forgets the name.

An [ordinal comparison on a single projected round](rank-uniformity.md)
also suffices when hidden names remain shared with live children.

[`unsound_iff_delay_and_overlap`][std] and [`not_markedCuts_iff`][typed]
require any failure of soundness to have one enabled, derivable,
semantically valid square with **both** the [delay obstruction][delay]
and [`RecurringOverlap`][cut]. For the latter, from one fixed fitting
source start, every sufficiently large batch admits a marked prefix
ending with live descendants. Some hidden input atom belongs to
**every** finite support of the continuation and **every** joint
support of the surroundings. The atom and path can vary with batch
length. The two obstructions can use different observers and starts.
Overlap alone does not refute uniformity.

The separation proof cannot rename such an atom on just one side.
Finite matching prefixes alone give no common delay bound.
[Induction on the revised derivation](ranked-derivations.md) proves
unrestricted outer uniformity even with overlap and `flip`.

## Reproduce

The [changing-ID example][example] passes back a fresh, already
joined thread ID every round. `square_on_runs` uses the released
fork–join law on runs. The old square supplies safety only. The client
also checks that detach followed by return fails the discipline.
Save the Lean block as `Client.lean` in a temporary directory `d`
with an absolute path. Run from the repository root.

```sh
make check CHECK_TARGETS="+Silmaril.SSA.Refinement.UniformSwap.Example.Thms"
lake env lean -R "$d" -DautoImplicit=false -DwarningAsError=true -o "$d/Client.olean" "$d/Client.lean"
lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" leanchecker --fresh Client' sh "$d"
```

```lean
module
import Silmaril.SSA.Refinement.UniformSwap.Example.Thms

namespace SSA.Designated.SC.Std.UniformSwap
open UniformReserve.Fresh
open Pool.UniformSwap

example : Ref.UniformSwap.MarkedCuts M source erase :=
  Ref.UniformSwap.markedCuts_of_joined joined_source

example : CEqLab (RunOrder.SC.Std.poolEq ℕ) K loopL loopR M := loop_on_runs

example (a : ℕ) :
    ¬ Joined {a} (Pool.detachN a (Tree.ret ()) : (thr ℕ).Tr Unit) := by
  intro h
  have k := (joined_node.mp h).2 PUnit.unit
  have empty : ({a} : Finset ℕ) = ∅ := (k 1).1 () rfl
  exact (Finset.singleton_ne_empty a) empty

end SSA.Designated.SC.Std.UniformSwap

namespace SSA.RunOrder.SC.Std
open Designated.Ref Designated.Ref.UniformSwap
open _root_.SSA.Std (equivariantD16 noInventD16 localActD16)
open scoped ProdAlg

example {R : Bool → SSA.Ref.CRuleD16 → Prop} (bad : ¬ Sound ℕ R) :
    ∃ x : OuterSquare ℕ R,
      UniformDer.Square (poolEq ℕ) x.K x.M x.M' x.t x.t' x.h ∧
      ¬ (∀ γ a, Pool.UniformSwap.Joined ∅ (x.t.den γ a)) := by
  obtain ⟨x, sq, _, fail⟩ := unsound_iff_delay_and_overlap.mp bad
  exact ⟨x, sq, fun h => fail (markedCuts_of_joined h)⟩

end SSA.RunOrder.SC.Std
```

[credit]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[rules]: ../krishnaswami-run-order.md
[delay]: run-uniformity.md
[std]: ../../../../Silmaril/SSA/Refinement/UniformSwap/CheckedCuts/Thms.lean
[typed]: ../../../../Silmaril/SSA/Refinement/UniformSwap/MarkedCuts/Thms.lean
[marks]: ../../../../Silmaril/SSA/Refinement/UniformSwap/Checkpoint/Thms.lean
[square]: ../../../../Silmaril/SSA/Refinement/UniformSwap/Entry/Defs.lean
[dead]: ../../../../Silmaril/SSA/Refinement/RunUniformity/Typed/Thms.lean
[tree]: ../../../../Silmaril/SSA/Refinement/UniformSwap/Joined/Defs.lean
[joined]: ../../../../Silmaril/SSA/Refinement/UniformSwap/Joined/Thms.lean
[family]: ../../../../Silmaril/Proofs/SSA/Refinement/UniformSwap/JoinedPool.lean
[cut]: ../../../../Silmaril/SSA/Refinement/UniformSwap/Checkpoint/Defs.lean
[progress]: ../../../../Silmaril/Proofs/SSA/Refinement/UniformSwap/Checkpoints.lean
[endpoint]: ../../../../Silmaril/Proofs/SSA/Refinement/UniformSwap/Endpoint.lean
[example]: ../../../../Silmaril/SSA/Refinement/UniformSwap/Example/Thms.lean
