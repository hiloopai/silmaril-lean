# Why a tree with no thread nodes cannot jointly deadlock

[**Neel Krishnaswami**][notice], *ssa-v2*, “The concurrent calculus:
refinement and equality, an inventory and the options”,
`notes/concurrent/refinement.md` §§4.4, 4.8 at
`1df3cb17934d33043540b19d20eeca6dc938c1b3`. The version at
`259dd30857d2f9188fbfc7e00497ddec75556af3` singles out the corollary
for validity on runs. His [SC pools][stuck] and [run triple][valid] are
unchanged. The proofs and allocation example here are independent.

**Under I0, a run-valid tree with only base actions avoids joint deadlock
at every observer endpoint, even if it diverges.** Joint deadlock means
some thread remains, none is at bottom, and neither the pool nor its
observer can step. Bottom counts as divergence. A finished pool has
no live thread, even if its result is still in the outbox.

## Applying the theorem

Use [`SSA.Refinement.BaseProgress.avoids_of_validRuns`][api].
The conclusion `NoFault.Avoids M sem {Observations.dead}` excludes
`Pool.StuckAt` from every named, fitting singleton start admitted by
the stop post. The return and stop posts may both be name-indexed.
[This implies the earlier, weaker `Pool.NbU`][avoids]. A run-valid
lower tree also inherits avoidance from an upper tree by
`NoFault.On.avoids` in the five-clause order.

* **I0** says `∀ a w, M.step a w ≠ some ∅`. It allows undefined
  actions (`none`). [Run validity excludes local faults][domain],
  including failure to preserve a compatible frame. Without I0 even
  a safe base tree can [reach an empty choice](typed-endpoints.md).
* **No thread nodes** means the outer action tag is `inl` throughout
  the tree. `acts_base_iff` proves this equivalent to being exactly
  `Tree.thrF b` by bisimulation with the first segment. There is no
  depth bound. If the lift is given, `avoids` needs only membership in
  [the no-fault domain](no-fault.md).
* **One open run** needs still less. [`reached_base`][shape] preserves
  fit through internal steps and observer moves. Until return the
  original id alone is live, with a lifted continuation and the same
  tokens. At a live, non-bottom endpoint, `enabled` uses just the
  local fault check there. A return steps into the outbox. A base
  action has an outcome whose bound names can be chosen fresh for
  the current reservation and whole state, by [local progress][local].
  Thus `not_stuckAt` requires only fit and freedom from reachable
  local faults beside the given observer.

The name supply is infinite. No determinism, persistence, machine
equivariance, W1, termination or fairness premise is needed. This
proves availability of a step. It gives no guarantee that a scheduler
takes it or that the program returns.

## Heap allocation and locks

On the [standard heap machine][heap], `Std.step_nonempty` gives I0.
On the typed machine `(Std.modelD16 A).Mt`, use
[`TypedEndpoints.standard_I0`][standard], which handles permitted
ghost actions too. The test on the **outer** tag leaves the model's
own action signature intact.

Heap allocation is a base action. [`allocLoop v`][loop] allocates a
cell containing `v`, discards the address and repeats. Its run triple
has empty return and stop posts. `allocLoop_step` strictly increases
the known set and restores fit without moving the observer.
`allocLoop_divAt` iterates these real steps. An idle observer at the
empty part witnesses `allocLoop_not_total` despite `allocLoop_avoids`.

The table may contain locks, the part may carry tokens, and the
observer may move. The principal's `newlock`, `acquire`, `release`
and `destroy` all have outer tag `inr`, as do fork and join. The
theorem gives no guarantee for such code. In the standard
[held-lock test](open-lock.md), a valid acquire/release program can
jointly deadlock. The fact that it never forks is insufficient.

## Reproduce

Save the Lean block as `/tmp/BaseClient.lean` and run from the repository root.

```sh
T=Silmaril.SSA.Refinement
make check CHECK_TARGETS="+$T.BaseProgress.Allocation.Thms +$T.TypedEndpoints.Examples.Thms"
lake env lean -DautoImplicit=false -DwarningAsError=true /tmp/BaseClient.lean
lake env leanchecker --fresh "$T.BaseProgress.Allocation.Thms"
```

```lean
module

import Silmaril.SSA.Refinement.BaseProgress.Allocation.Thms
import Silmaril.SSA.Refinement.TypedEndpoints.Examples.Thms

open SSA Nom Pool Refinement BaseProgress
open scoped ProdAlg

variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {s D : Finset A}

-- The typed SC machine. The table may contain locks.
example {c : Tree (thrSigF A (SSA.Std.Fml A) (SSA.Std.modelD16 A).sig).R X}
    {Post Sp p} (base : Machine.Acts (fun a => Sum.isLeft a.kind) c)
    (valid : ValidRuns (SSA.Std.modelD16 A).Mt (SSA.Std.thrD16 A).sem Post Sp s c p)
    {E : Pool.Env A (Heap A) (SSA.Std.Fml A) X} [MulAction (FinPerm A) E.Q]
    {q q' : E.Q} {t T o} (sub : s ⊆ D) (st : Start E D T t p o q)
    (ho : StopOk (SSA.Std.thrD16 A).sem Sp o)
    (hf : Fits (SSA.Std.thrD16 A).sem (Cfg.one T t c p o) (E.part q)) :
    ¬ Pool.StuckAt (SSA.Std.modelD16 A).Mt (SSA.Std.thrD16 A).sem E D (Cfg.one T t c p o) q q' :=
  avoids_of_validRuns TypedEndpoints.standard_I0 base valid E D q t T o sub st ho hf _ rfl q'

-- Real heap instructions. The stored value can itself contain names.
example (v : Val A) (hv : supp v ⊆ D) :
    let M := SSA.Std.mach A
    let sem : PUnit → Set (Part A (Heap A) PUnit) := fun _ => Set.univ
    let c := Tree.thrF (𝔸 := A) (Fml := PUnit) (allocLoop v)
    let p := (SepAlg.emp, SepAlg.emp)
    ValidRuns M sem (fun _ => ∅) (fun _ => ∅) D c p ∧
      NoFault.Avoids M sem {Observations.dead} (fun _ => ∅) D c p ∧
      ¬ NoFault.RunTotal M sem Set.univ (fun _ => ∅) D c p :=
  ⟨allocLoop_valid hv, allocLoop_avoids hv, allocLoop_not_total hv⟩

#print axioms SSA.Refinement.BaseProgress.avoids_of_validRuns
#print axioms SSA.Refinement.BaseProgress.allocLoop_step
#print axioms SSA.Refinement.BaseProgress.allocLoop_not_total
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[stuck]: ../../../../Silmaril/SSA/KrishnaswamiBridge/Thread/PoolStuck/Defs.lean
[valid]: ../../../../Silmaril/SSA/KrishnaswamiValidity/Thread/PoolValid/Defs.lean
[api]: ../../../../Silmaril/SSA/Refinement/BaseProgress/Thms.lean
[avoids]: ../../../../Silmaril/SSA/Refinement/NoFault/Rigidity/Thms.lean
[domain]: ../../../../Silmaril/SSA/Refinement/RunOrder/Thms.lean
[shape]: ../../../../Silmaril/SSA/Refinement/DeterministicPools/Thms.lean
[local]: ../../../../Silmaril/SSA/Refinement/LocalOutcomes/Thms.lean
[heap]: ../../../../Silmaril/SSA/Krishnaswami/Std/HeapAlong/Thms.lean
[standard]: ../../../../Silmaril/SSA/Refinement/TypedEndpoints/Examples/Thms.lean
[loop]: ../../../../Silmaril/SSA/Refinement/BaseProgress/Allocation/Thms.lean
