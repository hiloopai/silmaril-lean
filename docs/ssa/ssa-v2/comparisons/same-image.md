# Does a forgotten feedback value affect an SC pool?

**Neel Krishnaswami**, [*ssa-v2*][credit], `notes/concurrent/refinement.md`
§4.15, question (O) and the proposed no-fork rule at
`64f20713c8112010468463a5306e49e4acf802cb` (blob
`435cb4d67e2904bf8c55015f55c3083741320b87`). The following are
independent proofs using his standard heap and [equality on runs][law].

Suppose two inputs of a loop satisfy its invariant at the same owned
part and project to the same value. Change just that input in one
thread of a known, sound pool. **Divergence at any given observer
state is unchanged, with arbitrary forks.** The same holds for
infinitely many marks on one run if the source joins its children at
arbitrarily late batch boundaries. In particular, **the no-fork rule
holds**. [Recurrence up to renaming](recurrence.md) also suffices
with permanently unjoined children. Unrestricted marked uniformity is open.

## Premises and proof index

Write `c` for the source body, `d` for the target and `τ` for the
projection. Take the original [semantic square][square] at all
invariant starts. It compares `c x` followed by `id + τ` with
`d (τ x)`. It requires validity on runs of both bodies and transports
the invariant only where a start exists. Binary choice is allowed.

For (O), use one named observer, one starting state and one
reservation `D` containing the fixed parameters and supports of
**both** inputs. [`Known`][known] includes support of the pool and
observer state. [`Sound`][sound] requires a fitting pool, supported
trees and no local faults throughout its reachable states. The
starting pool can have any number of peers. Only the tree at the
designated thread changes. The proofs derive soundness of the
other pools. They make no claim about arbitrary faulty starts.

| Public declaration | Scope |
| --- | --- |
| [`SSA.Designated.SC.Std.divAt_same_image`][main] | (O) for `DivAt`, both directions, at the very same endpoint. No condition on descendants or forgotten names. |
| [`SSA.Designated.Ref.RunLimit.projection_divAt`, `same_image_sound`][main] | Compare source with target directly. Soundness transfer needs no finiteness. Endpoint transfer needs finite nominal base outcomes. |
| [`SSA.Pool.RunLimit.divAt_setThr`][pool] | Forward endpoint inclusion under a one-way square and soundness of the **target** pool. |
| [`SSA.Designated.SC.Std.infs_same_image_of_joinedBatches`, `unif_of_forkFree`][main] | Marked clause of (O) with the batch guard. Full semantic rule for a fork-free source. |
| [`SSA.Designated.SC.Std.fixUnif_runs_of_joinedBatches`, `fixUnif_runs_of_forkFree`][label] | Pure label map, partial label validity on runs and the body square give the equation with an arbitrary common exit. The target and exit may fork. |

### Two proofs of infinite behavior

For `DivAt`, [split off the peers][arrival], stop the observer at
the chosen endpoint and replay the finite prefix. Use a batch long
enough to postpone switching to the target until after the prefix.
Finite comparison pulls soundness back to this intermediate pool.
The [autonomous suffix proof][previous] then applies at the first
changed backedge. Krishnaswami's replacement law applies to the
whole batch with the target continuation, whose **full** forward
order is already proved. The argument never needs marked inclusion
for the unrestricted loop. [Compare both inputs][image] through
`d† (τ x)` and the unconditional reverse order. W1, machine
equivariance, no invention and locality of base actions are supplied
by the standard heap.

For `Infs`, [`JoinedBatches J c`][guard] asks, for each initial
`(x,p) ∈ J` and threshold `n`, for some `m ≥ n` at which the
tree of `m` rounds joins all its children before return or stop.
The check is structural on all replies. It permits divergence.
[`JoinedBatches.not_recurs`][label] excludes the live descendant
required by [recurring contact][contact] at that length. The earlier
marked coinduction then supplies a single run. `ForkFree` uses
Krishnaswami's `Machine.Acts` to exclude the fork node on every
branch. Neither guard restricts peers already present at the start.

The remaining case involves a child retaining a name across feedback.
An observer receiving only the projected value and part might lack
that name when it must resume the parent. Separate finite marked
prefixes cannot justify the required infinite suffix. The
[private-swap test][previous] gives another way to exclude failure.

## Run the client

The [source][example] forks an empty child, carries its handle past
feedback, joins it in the next round and remembers its ID. The target
keeps only the phase and any pending ID. [Lean checks][test] validity of
both bodies on runs, the square with empty exit post, and failure of
`KeepsNames` even in the waiting phase. The first round fails the
join check. From idle, even lengths work. From waiting, odd lengths
work. The example tests the rule without a variant or a bound on
the number of backedges.

```sh
d=$(mktemp -d)
doc=docs/ssa/ssa-v2/comparisons/same-image.md
awk '/^```lean$/ {p=1; next} /^```$/ {p=0} p' "$doc" > "$d/Client.lean"
make check CHECK_TARGETS="+Silmaril.SSA.LocalDivergence.Runs.Observer.SplitJoin.Thms"
lake env lean -R "$d" -DautoImplicit=false -DwarningAsError=true -o "$d/Client.olean" "$d/Client.lean"
lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" leanchecker --fresh Client' sh "$d"
```

```lean
module
import Silmaril.SSA.LocalDivergence.Runs.Observer.SplitJoin.Thms

namespace SSA.Designated.SC.Std

open Nom Pool Pool.UniformSwap SepAlg SplitJoin
open scoped Pointwise ProdAlg

example : ¬ KeepsNames ∅ (invariant ℕ) erase := forgets
example (a : ℕ) : ¬ ForkFree (source (.inl a)) :=
  fun no => not_joined a no.joined

-- No assumptions on the square, its validity or the join schedule.
example (x : State ℕ) :
    EquivRet (model ℕ).Mt (thr ℕ).sem (supp x ∪ supp (owned x))
      (Tree.dagger source x) (Tree.dagger target (erase x)) (owned x) :=
  (feedback x _ Finset.subset_union_left Finset.subset_union_right).2.2

variable {E : Pool.Env ℕ (Heap ℕ) (thr ℕ).Fml Unit}
  [MulAction (FinPerm ℕ) E.Q] {D : Finset ℕ}
  {σ : Cfg ℕ (model ℕ).sig (Heap ℕ) (thr ℕ).Fml Unit}
  {t : ℕ} {q z : E.Q} {x y : State ℕ}

-- The same phase and pending handle, possibly different remembered IDs.
theorem changeRemembered (eq : erase x = erase y)
    (sx : supp x ⊆ D) (sy : supp y ⊆ D)
    (ht : σ.pool.val t = some (Tree.dagger source x, owned x))
    (hk : Known E D σ q) (hs : Sound (model ℕ).Mt (thr ℕ).sem E (D, σ, q)) :
    let ρ := σ.setThr t (Tree.dagger source y) (owned x)
    (DivAt (model ℕ).Mt (thr ℕ).sem E D σ q z ↔ DivAt (model ℕ).Mt (thr ℕ).sem E D ρ q z) ∧
    (Infs (model ℕ).Mt (thr ℕ).sem E D σ q ↔ Infs (model ℕ).Mt (thr ℕ).sem E D ρ q) := by
  have unchanged : ∀ w, owned (erase w) = owned w := by
    intro w
    cases w <;> rfl
  have m : (y, owned x) ∈ invariant ℕ :=
    (unchanged x).symm.trans ((congrArg owned eq).trans (unchanged y))
  exact ⟨divAt_same_image square (Finset.empty_subset _) sx sy rfl m eq ht hk hs,
    infs_same_image_of_joinedBatches square (Finset.empty_subset _) sx sy rfl m eq ht hk hs batches⟩

end SSA.Designated.SC.Std
```

[credit]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[law]: krishnaswami-fix-unif-runs.md
[square]: ../../../../Silmaril/SSA/LocalDivergence/Runs/Uniformity/Defs.lean
[known]: ../../../../Silmaril/SSA/Krishnaswami/Thread/PoolEnv/Defs.lean
[sound]: ../../../../Silmaril/SSA/KrishnaswamiRuns/Thread/PoolInv/Defs.lean
[main]: ../../../../Silmaril/SSA/LocalDivergence/Runs/Observer/Thms.lean
[pool]: ../../../../Silmaril/SSA/LocalDivergence/Runs/Observer/Pool/Thms.lean
[label]: ../../../../Silmaril/SSA/LocalDivergence/Runs/Observer/Joined/Thms.lean
[guard]: ../../../../Silmaril/SSA/LocalDivergence/Runs/Observer/Defs.lean
[image]: ../../../../Silmaril/Proofs/SSA/LocalDivergence/Runs/Observer/Image.lean
[arrival]: ../../../../Silmaril/Proofs/SSA/LocalDivergence/Runs/Arrival.lean
[previous]: run-limit.md
[contact]: observer-contact.md
[example]: ../../../../Silmaril/SSA/LocalDivergence/Runs/Observer/SplitJoin/Defs.lean
[test]: ../../../../Silmaril/SSA/LocalDivergence/Runs/Observer/SplitJoin/Thms.lean
