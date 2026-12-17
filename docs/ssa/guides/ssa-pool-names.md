# Why K2 compares pool exits up to bound names

**Neel Krishnaswami** wrote *ssa-v2*, including K2 and the unused-lock argument.
See the [attribution and pin](../../../NOTICES/KrishnaswamiSSA/README.md)
at `80df7eaef18731316a51ccf036a32b6eb662b033`. The witness, classification and
empty-table example below are new Lean proofs using the unchanged scheduler and pool.

**The literal converse fails.** Put a free lock named 0 in the table. Run one
main thread that allocates a lock and returns its name. With an empty heap,
the scheduler tree has an exit with binder set `{0}`, result `0` and the same
empty heap. The pool has no such exit. It can return a different private name
with exactly the same nominal outcome.

For the separate question of when a known name can leave a pool round,
see [name flow, disclosure and repair through free locks](ssa-round-names.md).

## The source claim

- `notes/concurrent/theorems.md`, K2, assumes an equivariant machine and
  identifies exits up to the choice of bound names.
- `notes/concurrent/proofs-safety.md`, K2, singles out an unused lock.
  The pool checks freshness against the scheduler state as well as the machine
  state. A tree step checks the current tree and the machine state. The note
  explicitly dispenses with (I8).
- `lean/SSA/Thread/Pool.lean`, “What is not proved, and why”, states the
  failure of the literal implication. See the [ported passage](../../../Silmaril/SSA/Krishnaswami/Thread/Pool/Defs.lean#L57-L64)
  and the [existing adequacy theorems](../../../Silmaril/SSA/Krishnaswami/Thread/Pool/Thms.lean#L403-L426).

The [K2 index](../ssa-v2/concurrent.md#safety) lists the original observations.
This development addresses only the qualification on exits. It uses
`Machine.exits_of_poolExits` for the direction preserving literal names, and
`Machine.poolExits_of_exits` for the converse with equality of `Nom.Res.mk`.
The stronger premise of `poolExits_of_exitsAv` requires avoidance throughout
the run, including the initial scheduler support. The conflicting choice
violates that premise.

## Exact boundary for one allocation

Import [`Silmaril.SSA.PoolNames.Thms`](../../../Silmaril/SSA/PoolNames/Thms.lean).
The [definitions](../../../Silmaril/SSA/PoolNames/Defs.lean) and theorems are
in `SSA.PoolNames`. Let `σ = pool 𝔸 S L` with any lock table `L`.
The main thread does `newlock` and returns the result. There are no children.

| Literal exit from `w` with binders `B`, result `x` and final state `v` | Necessary and sufficient conditions |
| --- | --- |
| `scheduler_iff` | `B = {x}`, `v = w`, `x ∉ supp w` |
| `pool_iff` | The same conditions and `x ∉ L.dom` |

Consequently `literal_iff` gives literal agreement for **all** exits of this
thread at `w` exactly when `L.dom ⊆ supp w`. This criterion is specific to
this thread. It does not characterize arbitrary pools.

The [scheduler proof](../../../Silmaril/Proofs/SSA/PoolNames/Scheduler.lean)
unfolds `pick`. After the main thread is selected the remaining tree is
`fresh` followed by return, because the updated scheduler state is done.
The entire run tree is independent of `L` and supported by the empty set
(`run_support`). The scheduler state's support is exactly `L.dom`.
For `unused 𝔸 S x` it is `{x}` (`unused_support`).

The [exit proof](../../../Silmaril/Proofs/SSA/PoolNames/Exits.lean) gives
`collision` for every `x ∉ supp w`. No base action runs. The classifications
and counterexample work for any machine on the pinned nominal types, with
infinite names and decidable name equality. Under K2's equivariance hypothesis,
`renamed` applies the existing adequacy theorem and proves that the pool
representative has a different name, the same final machine state and an
equal restricted result. Thus the witness confirms the qualification in K2.

## Starting with no locks

In [`twice`](../../../Silmaril/Proofs/SSA/PoolNames/Twice.lean), the main thread
allocates twice, discards the first name and returns the second. `first`
reaches the unused-lock configuration by an actual pool step. The scheduler
can select the same name again, so the union of the two binder sets is a
singleton (`initial_collision`). Every pool exit has two distinct binders
(`pool_card`). The first name is absent from the returned pair of result and
machine state. Nominal restriction ignores such unused binders by
[`Res.mk_inter_supp`](../../../Silmaril/SSA/Krishnaswami/Nom/Restriction/Part4/Thms.lean#L47).
This example concerns representatives in the run semantics. It makes no
claim about lock reuse in a concrete implementation.

## Reproduce

```sh
lake build --wfail +Silmaril.SSA.PoolNames.Thms +Silmaril.SSA.Krishnaswami.Std.Model.Thms
make check CHECK_TARGETS=+Silmaril.SSA.PoolNames.Thms
lake env leanchecker --fresh Silmaril.SSA.PoolNames.Thms
```

Save the following as `PoolNamesClient.lean` and run
`lake env lean -DautoImplicit=false -DwarningAsError=true PoolNamesClient.lean`.

```lean
import Silmaril.SSA.PoolNames.Thms
import Silmaril.SSA.Krishnaswami.Std.Model.Thms

open SSA SSA.Nom SSA.Machine SSA.PoolNames

noncomputable section
private abbrev M := SSA.Std.mach ℕ
private abbrev w : Heap ℕ := SepAlg.emp
private abbrev σ := unused ℕ (SSA.Std.asig ℕ) 0
private abbrev start := twice ℕ (SSA.Std.asig ℕ)

private theorem fresh_zero : 0 ∉ supp (𝔸 := ℕ) w := by
  rw [show supp (𝔸 := ℕ) w = ∅ from SSA.supp_emp]
  exact Finset.notMem_empty _

example : supp (𝔸 := ℕ) σ = {0} := unused_support 0

example : PoolStep M start w {0} σ w := first M fresh_zero

example : M.withSched.Exits (run σ) w {0} 0 w ∧ ¬ PoolExits M σ w {0} 0 w :=
  collision M fresh_zero

example : ∃ y : ℕ, y ≠ 0 ∧ y ∉ supp w ∧ PoolExits M σ w {y} y w ∧
    Res.mk {0} (0, w) = Res.mk {y} (y, w) :=
  renamed SSA.Std.equivariant fresh_zero

example : M.withSched.Exits (run start) w {0} 0 w ∧ ¬ PoolExits M start w {0} 0 w :=
  initial_collision M fresh_zero

#print axioms SSA.PoolNames.collision
#print axioms SSA.PoolNames.renamed
#print axioms SSA.PoolNames.initial_collision
```
