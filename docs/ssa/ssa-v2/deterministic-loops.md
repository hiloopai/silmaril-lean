# Deterministic feedback on SC runs

**Neel Krishnaswami** defined the effects, the thread and heap machines,
their order on runs and the feedback premise in *ssa-v2*. See the
[author and third-party notices](../../../NOTICES/KrishnaswamiSSA/README.md)
and the [effect rules and source correspondence](comparisons/krishnaswami-effect-gen.md).
The proofs in this topic are independent Silmaril additions.

[`SSA.RunEffects.DetLoop.standard`](../../../Silmaril/SSA/RunEffects/DetLoop/Thms.lean)
proves the original `SSA.SC.DetLoop (SSA.Designated.SC.Std.thr A)` for
every infinite name type with decidable equality. The result covers the
full designated sequentially consistent heap, including allocation.
It uses [Silmaril's deterministic sequencing theorem](deterministic-sequencing.md).
The region and label clients `reg_effR` and `lab_effR` supply both
determinacy premises to Krishnaswami's soundness theorems.
The [deterministic choice theorem](deterministic-choice.md) supplies
the separate equality premise for SC soundness on runs.

Together the two laws also identify
[Krishnaswami’s §7.13 determinacy closure](determinacy-closure.md)
with a single deterministic witness on the standard heap.

## What the law says

The loop body maps a nominal state to a thread tree. A left result
exits with a value. A right result supplies the next state. The invariant
relates states and owned parts, and grows with the finite set of known
names. At **every** supported entry in the invariant, the body must
be valid on runs with no stop, reestablish the invariant on feedback,
and satisfy `Pool.DetR`. A single finite set supports the body as a
function. The entry reservation contains that set and supports the
initial state. It need not contain all names of the owned part.

The conclusion is `Pool.DetR` for `Tree.dagger`. At a finite extension
of the reservation, one supported base tree bounds **all** the loop's
open observations. That tree has a single nominal outcome in every
compatible frame. The order compares completed pools, finite observer
endpoints, autonomous divergence at an endpoint, infinitely many marked
observer moves and joint deadlock. The conclusion does not assert
termination, uniqueness of intermediate heaps, or equivalence to the
base tree.

## Why one bound works

All names below are in `SSA.RunEffects.DetLoop`.

1. [`cutOff`](../../../Silmaril/SSA/RunEffects/DetLoop/Model.lean) applies
   sequencing inductively to bottom cutoffs. The postcondition may hold
   at a reservation larger than the continuation's. Induct there and
   absorb the extra names into the continuation's private reservation.
   For the whole loop, first add the names of the starting part using
   monotonicity of the invariant. Finally use `Pool.DetR.forget`.
2. If a cutoff's bound has one exit on the owned state, it cannot
   diverge there. Persistence projects any open divergence back to
   that state. Thus a reachable cutoff thread can never be at bottom.
   [`below_cut` and `below_of_exit`](../../../Silmaril/SSA/RunEffects/DetLoop/Exit.lean)
   simulate the full loop with this cutoff, preserving marks and
   completed pools. The same bound works for the loop. More generally
   `below_cut_of_no_bot` permits infinitely many internal steps if
   no reachable thread is at bottom.
3. Otherwise the bounds have no exit. [`freeThenBot`](../../../Silmaril/SSA/RunEffects/DetLoop/Defs.lean)
   frees a duplicate-free enumeration of the owned heap and then diverges.
   [The heap proofs](../../../Silmaril/SSA/RunEffects/DetLoop/Heap.lean)
   establish support, determinacy under framing, absence of exits and
   `Releases`. The program reaches bottom by steps alone, with empty
   base ownership, the original tokens and table, and no new known names.
   [`freeThenBot_not_below_bot`](../../../Silmaril/SSA/RunEffects/DetLoop/Separation.lean)
   explains why starting at bottom would fail. A named observer can
   claim the released nonempty heap. Plain bottom keeps it.
4. [`nonexit_le`](../../../Silmaril/SSA/RunEffects/DetLoop/Limit.lean)
   bounds each nonreturning base program by the releasing program.
   The two endpoints of the resulting cutoff comparison are valid
   at the original reservation, so the order forgets each cutoff's
   private names separately. There is no finite union over all cutoffs.
5. [`cut_word`](../../../Silmaril/SSA/RunEffects/DetLoop/Prefix.lean)
   preserves each finite observer history literally at some cutoff.
   A nonreturning base program has no outbox result and cannot change
   the table itself. The observer labels determine the table updates.
   Each next label is therefore possible beside the same bottom thread
   with the retained tokens. Replay uses the source move's learned
   names, keeps a subset of the source reservation, and preserves the
   mark. This gives one infinite marked run. Finite endpoint coverage
   alone would not justify that step. Joint deadlock has a finite
   witness and transfers through a cutoff.

## Scope and source correspondence

- `notes/concurrent/invariant-safety.md` §§7.3 and 7.10, especially
  (L20), and `lean/SSA/SC/Conc/EffOrderFix.lean` at
  `85c8a51549491e30ec0193ed6b5333229ba071b8` give the open hypothesis
  (hDetFix). It is unchanged at `34af351999ebc09302b5b98103b3078a7c7ba77e`.
  The public [definition](../../../Silmaril/SSA/KrishnaswamiEffectGen/Conc/EffOrderFix/Defs.lean)
  is exported as `SSA.SC.DetLoop`. This topic does not change it.
- `lean/SSA/SC/Thread/EffR.lean` and `Conc/EffOrderGen.lean` give
  `DetR` and `DetSeq`. `Thread/PoolLoopCong.lean`, `PoolUnif.lean`
  and `PoolLeRLoop.lean` provide the finite cutoff and root arguments.
  The proof also uses Silmaril's [literal histories](../../../Silmaril/SSA/PoolTraces/History/Thms.lean),
  [projection to the owned state](../../../Silmaril/SSA/Refinement/DeterministicPools/Thms.lean)
  and [demand observer](../../../Silmaril/SSA/Refinement/DivergentChoice/Thms.lean).
- For other machines, `of_cutoffs` gives a sufficient condition at a
  single part. The model theorem `of_release` assumes W1, persistent
  actions, equivariance, no invention of names, no blocking action,
  `DetSeq` and a supported deterministic nonreturning release program
  at each part. The exiting-cutoff argument needs no release.
- In §7.11 (D6) at `26b65f27bbb41acd9277548fd81c824699bcaaa2`,
  Krishnaswami describes a possible obstruction to an unrestricted
  model theorem. In his example, each round can relinquish a smaller
  share using more distinct names. An observer can demand the accumulated
  shares. A base program with fixed finite support and nameless action
  results would eventually run out of names. The author leaves the
  model laws and the comparison for each round unchecked. This topic
  neither formalizes that counterexample nor assumes the fresh-name
  generator proposed in (D7). On the standard heap, a single program
  can release the entire base part before any observer move. This avoids
  having to reproduce the different rounds with one supply of names.
- The clients of `lean/SSA/SC/Std/SoundOrder.lean` exclude `roInv` in
  both settings of the rule flag and `eqEffectReg`, `eqEffectLab` at
  flag false. These exclusions concern the clients. Neither limits the
  standard feedback theorem.

## Example and checks

[`allocLoop`](../../../Silmaril/SSA/RunEffects/DetLoop/Checks.lean) stores
the preceding address in a new cell. A Boolean selects fresh-address
feedback or immediate exit. The initial reservation is just the input
address, even for a part with other names.

```sh
m=Silmaril.SSA.RunEffects.DetLoop.Checks
lake build --wfail "+$m"
make check CHECK_TARGETS="+$m"
lake env leanchecker --fresh "$m"
node tests/ssa/krishnaswami/check_docs.cjs
```
