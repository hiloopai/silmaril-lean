# Joint deadlock in SC program contexts

**Neel Krishnaswami**, [*ssa-v2*][notice],
`865fa836e3bbe72b85a7368a80407a1c2f2f4c3c`,
`notes/concurrent/refinement.md` §§4.2, 4.11–12, blob
`041188afdbbe691886434d74f2f4a221e96da4f2`.
The [order][order] observes joint deadlock at an observer endpoint
with a live pool and no thread at bottom. The [local reordering
laws][local] concern a different use of finite runs.

## Loop cuts

**Every particular loop deadlock persists through every sufficiently
long cut, independently of what follows the cut.** This is the
finite-run step of the proposed loop proof. It does not require
safety, fairness, finite branching or nonempty action outcomes.

| Obligation in §4.2 | Public result in [`SSA.Refinement.Context`][cut] |
| --- | --- |
| Replay with spare rounds | `cut_reserve` fixes a final shadow pool and a budget `n` for the run. For **every** reserve `k` and fallback `d`, cuts with at least `n + k` rounds leave at least `k` rounds in every final live tree. |
| Preserve the final roots | `cut_heads` also requires that the endpoint have no thread at bottom. The bound includes the maximum number of silent restarts needed to expose a root over the finite live pool. Names, observer state, tables, parts, tokens, outbox and rest match. |
| Transfer the fifth observation | `same_dead` applies Krishnaswami’s [root criterion X2][roots]. `cut_stuck` specializes the result to an arbitrary singleton loop start. |
| Is one cut enough for all inputs? | `Countdown.loop_waits` and `Countdown.cut_iff` exhibit an exact threshold on the counter machine, even for a zero-transition observation. |

The first proof adapts Krishnaswami’s [`cut_reach`][oldcut] in
`lean/SSA/SC/Thread/PoolLoopCong.lean`. The reserve, simultaneous
root bound and threshold example are new. The shadow records trees
whose right returns restart the loop. Its endpoint is fixed **before**
choosing the reserve. Otherwise the maximum needed at that endpoint
could itself depend on the reserve. The cut can change continuations
below the final roots. This argument alone does not compare successive
bodies or infinite runs.

## Replacing the prefix of a sequence

[`bind_left`][resume] compares `c.bind d` with `c'.bind d` when
`c ≤ c'` in the five-observation order. It assumes W1, persistent
equivariant actions without name invention, equivariant formula
interpretation and support for the continuation function. Both
composites belong to `NoFault.Domain`. The comparison uses the same
stop post throughout. Starting with the empty post for the prefixes
also works by `NoFault.Order.weaken`.

The proof adapts Krishnaswami’s `PoolSeq` to his
[`resume_split_sound`][rs]. Unlike a triple’s [sequencing rule][j4],
this theorem transports observations between two programs.
The key to the fifth observation is the difference between an
unconsumed result and an active continuation.

1. Split the lower run beside the observer that resumes results.
   Its administrative return and delivery steps need not yet be
   finished. `normalize_dead` takes finitely many such steps,
   decreasing the measure in the reverse weak simulation.
2. At joint deadlock `empty_pending` proves that every result has
   been delivered. A remaining result would enable a move transferring
   its part and token to the continuation.
3. Use the prefix’s stuck observation if a prefix thread remains.
   Otherwise use its exact end observation. Merge the upper run.
   Splitting back has zero stuttering measure, so the merged state
   has no transition either. X1 accounts for changes of known names.

## Reproduce

Save the Lean block as `Cut.lean` outside the library.

```sh
make check CHECK_TARGETS=+Silmaril.SSA.Refinement.Context.Cut.Thms
lake env lean -DwarningAsError=true Cut.lean
lake env leanchecker --fresh Silmaril.SSA.Refinement.Context.Cut.Thms
```

```lean
module
import Silmaril.SSA.Refinement.Context.Cut.Thms

open SSA SSA.Refinement.Context SSA.Refinement.Observations.Examples

example (n : ℕ) : ∃ k : ℕ, ∀ m ≥ k, ∀ d : ℕ → Program,
    Countdown.stuck (Tree.cutOff Countdown.body d m n) :=
  cut_stuck (Countdown.loop_waits n)

example (m : ℕ) : Countdown.stuck (Tree.dagger Countdown.body m) ∧
    ¬ Countdown.stuck (Tree.cutOff Countdown.body (fun _ => ⊥) m m) :=
  ⟨Countdown.loop_waits m, fun h => Nat.lt_irrefl m ((Countdown.cut_iff m m).mp h)⟩

#print axioms cut_heads
#print axioms cut_stuck
#print axioms Countdown.cut_iff
```

Save this example as `Resume.lean`. The prefix comparison is
symmetric and uses the empty stop post. The contexts use any post.

```sh
make check CHECK_TARGETS=+Silmaril.SSA.Refinement.Context.Resume.Thms
lake env lean -DwarningAsError=true Resume.lean
lake env leanchecker --fresh Silmaril.SSA.Refinement.Context.Resume.Thms
```

```lean
module
import Silmaril.SSA.Refinement.Context.Resume.Thms
import Silmaril.SSA.Refinement.Observations.Examples.Thms

open SSA SSA.Nom SSA.Pool SSA.Refinement SSA.Machine.DetCounter
open SSA.Refinement.Observations.Examples
attribute [local instance] parts tokens

example (c c' : Program) (d : PUnit → Program) (Sp : Finset ℕ → Set (Part ℕ World PUnit))
    (hd : FunSupports (↑(∅ : Finset ℕ) : Set ℕ) d)
    (h : NoFault.EquivS (mach ℕ) sem (fun _ => ∅) ∅ c c' owned)
    (l : NoFault.Domain (mach ℕ) sem Sp ∅ (c.bind d) owned)
    (r : NoFault.Domain (mach ℕ) sem Sp ∅ (c'.bind d) owned) :
    NoFault.EquivS (mach ℕ) sem Sp ∅ (c.bind d) (c'.bind d) owned := by
  have incl : ∀ B, (∅ : Set (Part ℕ World PUnit)) ⊆ Sp B := fun _ => Set.empty_subset _
  exact ⟨Context.bind_left tok_w1 mach_persAct mach_equivariant mach_noInvent sem_equivariant
      hd (Finset.Subset.refl _) (NoFault.Order.weaken h.1 subset_rfl (Finset.Subset.refl _) incl) l r,
    Context.bind_left tok_w1 mach_persAct mach_equivariant mach_noInvent sem_equivariant
      hd (Finset.Subset.refl _) (NoFault.Order.weaken h.2 subset_rfl (Finset.Subset.refl _) incl) r l⟩

#print axioms Context.bind_left
```

[resume]: ../../../../Silmaril/SSA/Refinement/Context/Resume/Thms.lean
[rs]: ../../../../Silmaril/SSA/KrishnaswamiRuns/Thread/PoolResume/Thms.lean
[j4]: run-bind.md
[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[order]: no-fault.md
[local]: reorder.md
[cut]: ../../../../Silmaril/SSA/Refinement/Context/Cut/Thms.lean
[oldcut]: ../../../../Silmaril/SSA/Krishnaswami/Thread/PoolLoopCong/Thms.lean
[roots]: ../../../../Silmaril/SSA/KrishnaswamiBridge/Thread/PoolStuck/Thms.lean
