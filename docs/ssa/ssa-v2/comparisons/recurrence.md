# Infinitely many marks with an unjoined child

**Neel Krishnaswami**, [*ssa-v2*][credit], `notes/concurrent/refinement.md`
§4.15 (O) at `e4bd9661e941d1788c6ad5e4a84aba8863290c72`
(blob `435cb4d67e2904bf8c55015f55c3083741320b87`).
The question is also in revision `014e1d3abdbd796da37553646f2c993516745ff8`.
These independent proofs use his standard SC heap, including binary
choice, and his equality on runs.

**A receiving pool can keep children alive forever if its autonomous
executions revisit configurations up to renaming.** This suffices for
infinitely many observer marks on **one** run. The reservation can
grow without bound. No fairness, bound on the time between marks,
or eventual join is assumed.

## Which pool must recur?

Take the [body square][square] for source `c`, target `d` and map
`τ`. The bodies are valid on runs and `c x` followed by `id + τ`
agrees with `d (τ x)` at every invariant entry. Use the [same
starting conditions as for divergence][same]. In particular, both
inputs lie in the invariant at **the same part** `p`, have the same
image and have support in the initial reservation. The source pool
is known and sound. Change only the designated thread.

| [Standard heap API][std] in `SSA.Designated.SC.Std` | Result |
| --- | --- |
| `infs_same_image_of_recurrent` | Change `c† x` to `c† y` preserving `Infs`. Check recurrence in **either** the pool with `d† (τ x)` **or** the one with `c† y`. |
| `unif_of_recurrent` | Full open feedback equation at an entry, with validity, the given exit post and stuckness. Check `RecurrentAt` only on `d† (τ x)`. |
| `infs_same_image_escape` | If the change loses `Infs`, one named schedule succeeds on `c† x` and yields **two** escaping internal paths, one in each receiving pool. Their schedule positions need not agree. |

[Recurrent][defs] quantifies over infinite sequences of internal
steps from any reachable position. On each sequence some configuration
must occur arbitrarily late up to a **single finite permutation of
the whole configuration** at each return. This includes all threads,
owned parts, tables, tokens, outbox and rest. The observer stays still
on these steps. In `RecurrentAt` the initial pool has one thread, so
peers placed in the observer need no recurrence proof. An easier
sufficient check, [`FiniteInternal.recurrent`][pool], bounds the
number of orbits in each internal closure separately.

## Why finite demands suffice under this guard

1. [Fix a named schedule][count] from a successful run. A signed count
   on its cursor recovers the number of marks from the endpoint.
   [Finite coverage with peers][cover] thus transfers every finite
   demand, even if the witnesses disagree about internal delays.
2. If no single run succeeds, [extract one internal path][escape].
   An unmarked move consumes a pending letter. Minimize the number
   remaining where every marked move loses unbounded demand. Now
   **any** next move loses it. Finite branching modulo simulation
   lets us follow shortest waits for arbitrarily large demands.
3. At indices `i < j` on this path, [`Escape.no_shortcut`][delay]
   gives arbitrarily large `n` and a delay `k` for which a move
   after `k` internal steps with at least `n` further marks is
   possible at `j` but impossible at `i`.
4. [`repeat_fixing`][pool] refines a cofinally recurring orbit to
   one recurring under permutations fixing a chosen finite register.
   Fix the parameters and a support of the frozen observer. The
   permutation now agrees on every shared name. [`rename_delay`][pool]
   enlarges and then reduces the reservation while preserving `k`.
   A return would give the forbidden shortcut.

Thus each escaping path [leaves every orbit][path]. The argument
requires no common permutation of an infinite trace. It uses the
finite support of **one** observer position at a time.

## What is still open?

Without recurrence, does `Infs` at `c† x` imply `Infs` at `c† y`
under the starting conditions above? The body square has not been
shown to exclude both escaping paths. Their existence alone would
also fall short of a counterexample. [Divergence at an observer
state is already settled][same]. The [abstract finite-branching
counter][counter] rules out inferring infinitely many marks from
finite demands alone. A [standard heap lock test](lock-budget.md)
exhibits the failure with a detached child and a valid body square,
even along a path that alternates both actors. Fair scheduling would change the run
quantifier and does not justify this inference. Krishnaswami's
later plan replaces individual rounds against scripts of their
surroundings. This proof does not establish that replacements with
private names and live descendants can be combined that way.

## Run the client

The [example][det] forks, detaches and carries the child's ID around
the source backedge. Both threads execute binary choices forever,
discarding the replies. Projection forgets the ID. In this example
the projected bodies agree as trees. [`square`, `forgets` and
`not_joined`][example] check validity, equality and failure of both
earlier guards. The projected pool eventually stays constant during
any internal run. Its recurrence proof works independently of the source.

[`witness` and `block`][example] schedule parent 0 and child 1
between consecutive marks. The child still has its run token after
its table entry disappears. Each mark replaces the observer's one
register with a fresh name. The observer can mark independently, so
the example exhibits a possible schedule and does not require all
schedules to make progress.

```sh
d=$(mktemp -d)
doc=docs/ssa/ssa-v2/comparisons/recurrence.md
awk '/^```lean$/ {p=1; next} /^```$/ {p=0} p' "$doc" > "$d/Client.lean"
make check CHECK_TARGETS="+Silmaril.SSA.LocalDivergence.Runs.Recurrence.Detached.Thms"
lake env lean -R "$d" -DautoImplicit=false -DwarningAsError=true -o "$d/Client.olean" "$d/Client.lean"
lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" leanchecker --fresh Client' sh "$d"
```

```lean
module
import Silmaril.SSA.LocalDivergence.Runs.Recurrence.Detached.Thms

namespace SSA.Designated.SC.Std.Detached

open Nom Pool SepAlg
open scoped Pointwise ProdAlg

attribute [local instance] SplitJoin.nominalFormula SplitJoin.nominalTokens SplitJoin.sepOwned

example : ¬ KeepsNames ∅ (invariant ℕ) erase := forgets
example : ¬ UniformSwap.JoinedBatches (invariant ℕ) source := not_joined

-- Change the remembered ID. Use the actual semantic square with arbitrary peers.
example {E : Pool.Env ℕ (Heap ℕ) (thr ℕ).Fml Unit} [MulAction (FinPerm ℕ) E.Q]
    {D : Finset ℕ} {σ : Config} {t : ℕ} {q : E.Q} {x y : State ℕ}
    (eq : erase x = erase y) (sx : supp x ⊆ D) (sy : supp y ⊆ D)
    (ht : σ.pool.val t = some (Tree.dagger source x, emp))
    (known : Known E D σ q) (sound : Sound (model ℕ).Mt (thr ℕ).sem E (D, σ, q))
    (h : Pool.RunLimit.FiniteInternal (model ℕ).Mt (thr ℕ).sem E D
      (σ.setThr t (Tree.dagger source y) emp) q)
    (yes : Infs (model ℕ).Mt (thr ℕ).sem E D σ q) :
    Infs (model ℕ).Mt (thr ℕ).sem E D (σ.setThr t (Tree.dagger source y) emp) q :=
  infs_same_image_of_recurrent square (Finset.empty_subset _) sx sy rfl rfl eq ht known sound
    (.inr h.recurrent) yes

-- The closed witness needs no finiteness or progress premise.
theorem source_marks :
    system.Inf ({0}, Cfg.one Tbl.nil 0 (Tree.dagger source (.inl ())) emp none, 0) := by
  obtain ⟨_, _, r, _, _, _, _, _, inf⟩ := witness
  have yes := Sys.Inf.of_reach r.reach inf
  have cmp := (feedback (.inl ()) {0} (supp_subset fun _ _ => rfl)).2.2.2
  have start : Start meter {0} Tbl.nil 0 emp none 0 :=
    ⟨meter_named.mono (Finset.empty_subset _), by simp, Tbl.supports_nil,
      supp_subset (fun π _ => NomSepAlg.smul_emp π), by simp, fun _ h => h 0 (by simp)⟩
  exact cmp.shows.infs meter {0} 0 0 Tbl.nil none subset_rfl start (stopOk_empty _)
    ⟨_, fitsAt_one (join_emp emp)⟩ yes

end SSA.Designated.SC.Std.Detached
```

[credit]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[same]: same-image.md
[square]: ../../../../Silmaril/SSA/LocalDivergence/Runs/Uniformity/Defs.lean
[std]: ../../../../Silmaril/SSA/LocalDivergence/Runs/Recurrence/Thms.lean
[defs]: ../../../../Silmaril/SSA/LocalDivergence/Runs/Recurrence/Defs.lean
[pool]: ../../../../Silmaril/SSA/LocalDivergence/Runs/Recurrence/Pool/Thms.lean
[count]: ../../../../Silmaril/Proofs/SSA/LocalDivergence/Runs/Recurrence/Count.lean
[cover]: ../../../../Silmaril/Proofs/SSA/LocalDivergence/Runs/Recurrence/Cover.lean
[escape]: ../../../../Silmaril/Proofs/SSA/Refinement/RunUniformity/Escape.lean
[delay]: ../../../../Silmaril/SSA/Refinement/RunUniformity/Escape/Thms.lean
[path]: ../../../../Silmaril/Proofs/SSA/LocalDivergence/Runs/Recurrence/Path.lean
[counter]: ../../../../Silmaril/SSA/Refinement/RunUniformity/Counter/Thms.lean
[det]: ../../../../Silmaril/SSA/LocalDivergence/Runs/Recurrence/Detached/Defs.lean
[example]: ../../../../Silmaril/SSA/LocalDivergence/Runs/Recurrence/Detached/Thms.lean
