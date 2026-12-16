# Parallel and spawn laws for Neel Krishnaswami’s *ssa-v2*

Neel Krishnaswami designed the calculus and proved the original scheduler
and machine theorems. See the [attribution and licenses](../../../NOTICES/KrishnaswamiSSA/README.md).
This topic adds proofs and corrections outside the pinned port. The reference
is `notes/lab-assertions-par.md` at revision
`80df7eaef18731316a51ccf036a32b6eb662b033`, note blob
`c69f0b598612f8c7d4cdfe73ff9b87269fed683b`. The underlying modules are
`lean/SSA/Par/{Interleave,Race,Spawn,ChRace,ChSpawn,Joined}.lean`.
The tree argument follows Krishnaswami’s proof of `Sched.race_bind`.

Import [Thms](Thms.lean) and open `Silmaril.SSA.SpawnLaws`.
Build with `lake build --wfail +Silmaril.SSA.SpawnLaws.Thms`.

## Two threads

| Note | Additional declaration | Observation |
|---|---|---|
| §§2, 10.3 | `rename_exit`, `joint_of_apart`, `rename_div_iff` | Global avoidance preserves exit classes and possible divergence. |
| §§10.3, 10.5–6 | `faults_inter_iff`, `faults_race_iff`, `faults_close_spawn_iff` | A fault is reachable exactly when the corresponding pool can fault. |
| §§10.5–6 | `exitsTo_race_iff`, `exitsTo_close_spawn_iff` | Nominal exits include the residual child until it is resumed. |
| §§10.5–6 | `finish_race`, `close_spawn_inter` | Resuming a finitely supported child gives the entire interleaving tree. |
| §§1.5, 10.11(b) | `spawn_ro` | The leaf that transfers the child is read-only. |
| §10.4 | `inter_not_monotone` | The conjecture about the prefix order fails for both arguments. |

In the last example both threads begin at bottom. The composite starts at
a choice node. Replacing either bottom by a return skips the choice and
gives bottom. Thus Scott continuity in the prefix order fails too. The
order up to scheduler choices in §10.10 is a different relation.

`JointStep` reserves the names of the current state and **both** live
trees. `PExits` additionally avoids a global set and all earlier allocations.
`rename_exit` compares the whole result in `Res`, so fresh representatives
can differ. It uses the interleaving to reuse Krishnaswami’s single-tree
renaming theorem. A name still held by the idle thread cannot be reused.
Equivariance and no invention are needed for the stated correspondences.

Here `race` stops immediately when the right thread returns. A left fault
at or beyond that point belongs to the resumed computation. The pool
predicate can test the cutoff at the end of a prefix because a returned
thread can never step again. Fault means an action with step `none`.
A blocked action returns an empty outcome set. None of the results imposes
fairness. The spawn leaf leaves the whole state unchanged but can transfer
the entire owned part to the running child.

## Terms and effects

Import [Image.Thms](Image/Thms.lean) and [ReadLoop.Thms](ReadLoop/Thms.lean).
These additions use Krishnaswami’s `lean/SSA/Ref/{Term,Ren,Par,Sound,Spawn}.lean`
and `lean/SSA/Par/SeqDiv.lean`. The action induction adapts his `RTm.acts_den`.
Build with

```sh
lake build --wfail +Silmaril.SSA.SpawnLaws.Image.Thms +Silmaril.SSA.SpawnLaws.ReadLoop.Thms
```

* §§1.3, 10.12. `serial` translates the label and region syntax `RTm`.
  `serialS` translates every constructor of the spawn syntax `STm` to
  an `RTm`. Both outputs are sequential. The `serial_identity` and
  `serial_idempotent` laws hold on syntax. The translation weakens the
  second thread under the first binder and uses stoup substitution.
* §§1.4, 10.12. `serial_reg` and `serial_lab` prove agreement of
  the original and translated first-layer terms. This includes nested
  parallel bodies, structural rules, existential weakening and both
  recursive label rules. Assume the hypotheses of `Ref.Der.sound`,
  `Progress` for nonfaulting base actions and `NoInhale` on the term.
  The thread premises of the parallel rule supply the remaining
  locality requirements. Agreement compares the original machine’s
  `out` in every frame, including possible divergence.
* §§1.2, 10.11–12. `ordered_valid`, `agree_ordered`, `par_comm`,
  `par_total` and `par_valid` give semantic rules. The total rule
  excludes blocking and divergence under every schedule. The effect
  is the conjunction of the child and continuation predicates for
  read-only behavior, determinism and name bounds. The pinned
  `Der.par` rule remains partial. No syntactic effect-expression
  shuffle or new axiom of `Der` is needed. `effect_of_serial`
  and `agree_of_serial` transfer effects and equations.
* §§1.5, 6.2, 10.11. `readLoop_typed`, `startLoop_typed` and
  `badRead_typed` use the original rules. `heap_counterexample`
  instantiates them with a singleton heap. Each iteration is a
  read-only ghost observation of the points-to assertion. The
  main thread returns the residual reader and owns the empty part.
  `not_valid_inv` refutes the stronger postcondition. A continuation
  that observes the empty predicate is typable under that impossible
  postcondition. `serial_badProgram` and `concurrent_badProgram`
  separate the two runs. The complete unsafe program is deliberately
  **not** claimed derivable under the sound spawn rules.

The first-layer theorem does not give an equation for open regions
that transfer live threads. Immediate return and the child’s resource
must remain observable there. The example uses a ghost read on the
original heap algebra and a scheduler-only base signature.

## Iteration and open regions

Import [Iteration.Thms](Iteration/Thms.lean) and build with
`lake build --wfail +Silmaril.SSA.SpawnLaws.Iteration.Thms`.
This extends `lean/SSA/Tree/Dagger.lean`, `Par/{ChSim,ChSpawn,SafeSpawn,Joined}.lean`
and `Ref/Spawn.lean`. The shared rules adapt Krishnaswami’s proofs for
the empty invariant.

* §10.10. `le_dagger` proves monotonicity of least iteration in
  scheduler simulation. Back edges and final results can have different
  relations. Immediate returns must match in both directions. This
  aligns finite strings of silent rounds, and an infinite string on
  both sides denotes bottom. Coinduction then matches finite heads.
  `rle_iterS`, `req_iterS` and `rle_joinP` specialize to regions.
* §§1.5, 10.10–11. `Below` is pointwise scheduler refinement of
  open terms. The six `below_*` constructor rules give congruence
  of its symmetric part `Equivalent`. These semantic equations
  preserve `Shared` judgments by `equivalent_safe`. They impose
  **no termination guarantee**. In `choice_divergence`, both trees
  have exactly the return head, but only `chooseAgain` can repeatedly
  choose the right branch forever.
* §§10.8–11. `Shared` uses Krishnaswami’s safety judgment with a
  common invariant. `share` permits any existing valid region to
  preserve it as a frame. The rules `shared_spawn`, `shared_seq`,
  `shared_par`, `shared_case` and `shared_iter` also compose
  regions that use the shared part. `shared_emp` recovers the original
  validity. Precision is needed for `safe_and` and `shared_roInv`.
  Two executions of the same step give the same total successor
  and frame, so cancellation and precision determine the private
  successor. Singleton invariants are precise. A semantic promise
  to keep the part still requires a joined region to give that
  whole part to the main result.

## Closing, effects and fork

Import [Translation.Thms](Translation/Thms.lean) and build with
`lake build --wfail +Silmaril.SSA.SpawnLaws.Translation.Thms`.
This connects §§1.5 and 10.6 to Krishnaswami’s later operations in
`lean/SSA/Thread/{Embed,Parts,SafeDLaws,TEq}.lean`.

* `inter_bind_right`, `close_seq`, `close_spawn` and
  `close_spawn_terms` are equalities of trees. At a spawn boundary
  even a main region that itself spawns can be closed separately
  and interleaved with the closed child. Sequencing needs the
  residual at the precise moment the first main thread returns.
* `maySpawn` is a conservative Boolean effect. A negative result
  certifies `Joined` by `collapse_eq`, an exact equality with a
  lifted first-layer term. The proof uses `joinP_lift` and
  `iterS_lift`, including silent iterations. `collapse` retains
  joins, whereas `serialS` eliminates them. A positive result says
  only that a spawn occurs syntactically. This effect is independent
  of the original effect algebra and does not license `ro-inv`
  without the premise that the region keeps its private part.
* `forkSpawn` translates one spawn boundary into the decorated
  thread signature. The fork transfers precisely the child's memory
  and no tokens. The parent detaches the fresh handle before
  continuing. The child stops with empty memory and tokens.
  `forget_detached` identifies the erased constructor with the
  original `Tree.spawn`. `fork_terms` proves the decorated
  `SafeD` judgment from the original `ValidS` premises and a
  concrete split, with the child's names known. It preserves the
  parent's tokens and memory postcondition. Nested computations
  inside the two closed branches retain the scheduler encoding.
  This is a safety translation at one boundary. It does not equate
  schedules or fresh handle traces of the two machines.

## Multiple spawns

Import [Multiple.Thms](Multiple/Thms.lean) and build with
`lake build --wfail +Silmaril.SSA.SpawnLaws.Multiple.Thms`.
This extends §10.12(c) to nested spawns on either side of a spawn.
The loop postcondition calculation follows Krishnaswami’s
`ValidS.iter` in `lean/SSA/Ref/Spawn.lean`.

* `serial_structured` takes a `DerS` derivation and the syntactic
  condition `Structured`. Under the same model, specification and
  progress hypotheses as `serial_reg`, closing the region agrees
  with `serialS`. This includes divergence. The induction composes
  at arbitrary depth via `image_spawn`, `agree_pair_image` and
  `agree_pair_bind`. In particular a chain of spawns needs no bound
  on the number of concurrent threads. See `image_twice` for two children.
* `Structured` requires inhale-free thread leaves. Sequence prefixes,
  both inputs of a parallel join and each loop body must have negative
  `maySpawn`. Both branches of a spawn, the suffix of a sequence,
  the join continuation and both case alternatives may spawn.
  `close_seq_lift`, `close_par_lift` and `close_iter_lift` justify
  the boundary conditions as tree equalities.

## Children crossing joins and sequences

Import [Residual.Thms](Residual/Thms.lean) and build with
`lake build --wfail +Silmaril.SSA.SpawnLaws.Residual.Thms`.
This extends §§10.3(f), 10.6, 10.9 and 10.12(c). The action and leaf
induction adapts Krishnaswami’s `Acts` proofs in
`lean/SSA/Par/{Nest,ActsLoop}.lean`. The machine, assertions,
scheduling operations and typing rules are those of the pinned port.

* `Bounds` strengthens `Acts` by testing the value at each return.
  `bounds_close` says exactly which child actions a closed action bound
  covers. `all_local` proves locality for `LocalThreads` at arbitrary
  spawn depth, **including spawning loops**.
* `Drains` and `drains_iff` characterize a thread with an empty exit
  part. Its only possible exiting observation in frame `f` is the
  unit result and `f`, without private names. No exit is promised.
  `residualPost` records the part retained by the main thread, the
  child's separate part, this guarantee and locality under renaming.
  `residual_support` uses the original postcondition's support.
  `open_thread` derives the resulting nominal triple from `ValidS`.
* `agree_close_seq` and `agree_close_join` distribute closing up
  to agreement. `agree_seq_terms` and `agree_par_terms` apply to
  valid local terms. `serial_residual` discharges all typing rules
  for `DerS`, `LocalThreads`, and `JoinedLoops` under the same model
  assumptions as `serial_structured`. It permits children from both
  join inputs and any sequence prefix. It still requires a syntactically
  spawn-free body at each loop, which may itself iterate indefinitely.

## Sequential image of the full local spawn calculus

Import [Loops.Thms](Loops/Thms.lean) and build with
`lake build --wfail +Silmaril.SSA.SpawnLaws.Loops.Thms`.
**`serial_spawn` removes the loop restriction** from `serial_residual`.
It proves the multiple-spawn and spawning-loop extension left open in
§10.12(c) and §11.6 of Neel Krishnaswami’s note. The added proofs use
his `lean/SSA/Run/{Rounds,IterAgree,Prefix,Triple}.lean`,
`Tree/DaggerLaws.lean`, and `Ref/Spawn.lean`. The calculations for
renaming a back edge and for the loop postcondition follow his
`LoopDiverges.agree` and `ValidS.iter`.

* Assume the hypotheses of `DerS.sound` plus `Progress`, a typing
  derivation and `LocalThreads`. Each lifted leaf is inhale-free and
  satisfies `RTm.Thr`. For well-formed leaves, `RTm.Wf.thr` derives
  the latter from locality of all model actions. No other syntactic
  restriction or bound on thread count remains. For every environment,
  initial part in the precondition and compatible frame, the closed
  region and `serialS` have identical `Machine.out`. Use
  `closed_eq_of_image` and `closed_effect_of_image` to transfer
  equations and partial effects.
* `loop_fusion` is independent of the spawn syntax. `LoopMap` checks
  a single round and ordinary triples. The change of loop state must
  have a unique, name-free exit whenever it cannot diverge.
  `exits_unroll` and `map_unroll` compare finite exits. For divergence,
  `nominal_coind` closes the invariant under permutations that fix
  the reserved names. This allows an actual run to use a different
  fresh representative than the one used to establish a back edge.
  There is no inference of divergence from arbitrarily long finite runs.
* `spawn_map` discharges these premises. The change of state
  `complete` finishes the live child. `child_progress` excludes a
  stuck child, and `complete_unique` uses the empty child postcondition.
  `agree_iterS` allows an incoming residual. `agree_iter_terms`
  starts with none, as in the syntax. In `forever_typed` and
  `forever_bot` the parent immediately takes another turn after
  spawning. The closed tree is bottom even if every child terminates.

The conclusion is about closed observations of the original scheduler.
It does not erase live children from open exits or identify schedules.
`Machine.out` records possible divergence, faults and nominal exits.
It has no separate flag for blocking. The proof does not use fairness,
assume that the child terminates, or cover lock interference.

## Lock interference

Import [LockOrder.Thms](LockOrder/Thms.lean) and build with
`lake build --wfail +Silmaril.SSA.SpawnLaws.LockOrder.Thms`.
The namespace `LockOrder` instantiates Krishnaswami’s
`Machine.lockMachine` and `Sched.lock` from `lean/SSA/Par/Lock.lean`
with two locks guarding the empty resource. The local machine leaves
the heap unchanged. The global state records availability.

* **The note’s example (§10.12).** Each thread takes both initially
  free locks and releases them in reverse order. Their first locks
  differ. `reach_deadlock` reaches the state with both locks held.
  `both_wait` shows that neither next acquisition has any outcome.
  `parallel_blocked` and `serial_success` separate reachable
  blocking from both serial orders.
* **Additional example.** Blocking has no flag in `Machine.out`.
  For an actual inequality of outcomes take two initially held locks.
  Each thread releases its lock and takes the other one. In
  `exchange_exits` both releases precede the acquisitions. Each
  serial order stops at its first acquisition. `exchange_out_ne`
  distinguishes the interleaving from either image without relying
  on a blocking flag or a fault. This machine tracks availability
  alone. In the exhibited schedules every release is by the thread
  assumed to hold that lock.

## Existential preconditions

Import [Weakening.Thms](Weakening/Thms.lean) and build with
`lake build --wfail +Silmaril.SSA.SpawnLaws.Weakening.Thms`.
This gives a semantic rule for the existential precondition left open
in §10.11. The syntax follows Krishnaswami’s renaming in
`lean/SSA/Ref/Ren.lean`. `den_renS` preserves the whole open tree,
and `serialS_ren` preserves the image under the same change of
environment. Both handle all binders and arbitrary spawning loops.

An existential witness can mention names outside the original environment.
`lower_region` removes them from the set reserved for future steps.
At each step the proof uses a fresh permutation fixing the current
tree and state. At the main return it transports the postcondition and
applies `lower_thread` to the returned child. The proof uses
equivariance and (W1). It needs neither progress nor thread locality.

`valid_exS_iff` identifies validity with an existential precondition
and validity of the weakened term under the explicit witness.
`derived_exS` starts from the original `DerS` premise and also gives
the sequential image under locality and progress. The original
inductive syntax of derivations is unchanged.

## Heap tests in changing frames

Import [Inhale.Thms](Inhale/Thms.lean) and build with
`lake build --wfail +Silmaril.SSA.SpawnLaws.Inhale.Thms`.
This completes §§2.1 and 6.3 on the original trees of
`lean/SSA/Model/InhalePar.lean`. Neel Krishnaswami's
`InhalePar.c1_out` proves equality on **every fixed heap**.
His `par_not_congr` separates the pools by an exit.
His `seq_no_exit_first` and `seq_no_exit_second` exclude that exit
in either serial order. The new proofs use his
`Par/{Agree,Ghost,Interleave}.lean` and the fault correspondence above.

* `Inhale.no_fault_joint` assigns the empty part to the tester and
  the cell at `l` to the transfer. `Inhale.no_div_joint` rules out
  divergence. `Inhale.joint_out` proves the full result `some ∅`.
  The joint test never finds both cells free.
* `Inhale.separate_out` puts a successful transfer in the actual
  interleaving's outcome set and excludes divergence.
  `Inhale.inter_out_ne` refutes congruence of fixed-frame agreement
  for two inhaling threads. This is a different failure from §6.2,
  where the hazard is continuing with a child's resource.
* For reuse, `Returning` permits a return or an action with
  well-founded continuations. `returning_pool` excludes divergence
  by nested induction. `returning_inter` transfers this fact to
  the scheduler. No bound on branching or fairness is needed.
  Blocking and faults require separate checks.

## Typed havoc and free

Import [Havoc.Thms](Havoc/Thms.lean) and build with
`lake build --wfail +Silmaril.SSA.SpawnLaws.Havoc.Thms`.
Neel Krishnaswami's `InhalePar.par_seq_fails` in
`lean/SSA/Model/InhalePar.lean` distinguishes an exit of a two-tree
pool from one serial order. The additions realize §§6.1, 6.4–6.5
with his `RTm.havoc`, `Der.par`, `Std.model` and `Std.specs`
(`Ref/{GhostLaws,Sound}.lean`, `Std/{Model,Specs,HeapAlong}.lean`).
The term binds the two locations as inputs. `Havoc.determinate`
covers aliasing, when the separating conjunction is unsatisfiable.
`Havoc.typed` and `Havoc.valid` give the derivation and its semantics
in partial mode. The independent `observationEffects` algebra makes
no read-only, determinism or name-bound promise for a join.

| On the heap `k ↦ 0 ∗ l ↦ 5`, for distinct locations | Exact possible final heaps |
|---|---|
| `Havoc.serial_out` (havoc, then free) | `k ↦ 0` |
| `Havoc.reverse_out` (free, then havoc) | `k ↦ 0` or `k ↦ 1 ∗ l ↦ 0` |
| `Havoc.parallel_out` | Both heaps above |

Each `Machine.OutIs` result also excludes faults and divergence.
`Havoc.not_agree` refutes unrestricted agreement with the sequential
image even for a derivable term. `Havoc.agree_freeFirst` identifies
the correct order in every compatible frame by Krishnaswami's
`Sched.agree_inter_seq_ghost` in `Par/SeqDiv.lean`. The left thread
inhales. The right thread is local and cannot block on an owned cell.
For an arbitrary local peer see also his `par_agree` in
`Par/Agree.lean`. The two inhaling peers in §6.3 lack this premise.

## Image typing and total correctness

Import [ImageTyping.Thms](ImageTyping/Thms.lean) and build with
`lake build --wfail +Silmaril.SSA.SpawnLaws.ImageTyping.Thms`.
Neel Krishnaswami's §1.3 discusses the earlier rules of §1.2.
The pinned `Der.par` adds a scheduler generator and is partial.
`DerS` has neither a mode nor an effect index. These proofs distinguish
syntactic derivations from the validity of a mode and the meaning of an effect.

* **Derivations.** `derive_then`, `derive_spawn_image` and
  `derive_ordered` implement the framing and substitution argument
  with the original `Der` rules in `lean/SSA/Ref/Sound.lean`.
  The product effects and mode in the conclusions are literal indices.
  Provide the second body under the unused variable. For a join the
  weakened product must support the predicates of the original product.
  This follows from `EffAlg.fx_wk` if weakening commutes with products.
  The pinned `Ref/Judge.lean` does not require that equation of an
  arbitrary effect algebra. These constructor rules do not claim a
  transformation of arbitrary syntactic derivations at the same index.
  `read_image_typed` and `havoc_image_typed` discharge the premises
  on the two counterexamples. Typability of the havoc image coexists
  with `Havoc.not_agree`.
* **First layer.** With the hypotheses of `serial_reg`,
  `image_valid_reg` and `image_valid_lab` preserve the original
  mode, postcondition and semantic effect. `unblocked_reg` and
  `unblocked_lab` exclude reachable blocking given base progress
  and absence of inhale. They do not require a derivation.
* **Spawning loops.** With the hypotheses of `serial_spawn`,
  `image_valid_spawn` gives the inherited partial triple.
  `serial_spawn_valid_iff` transfers **each** closed partial or total
  judgment, with any semantic effect, in both directions. In particular
  a total proof for the image suffices for the closed program.
  There is no general termination claim. Agreement of outcomes alone
  is insufficient because `TripleTotal` in `Run/Defs.lean` also excludes
  blocking. `all_local` and `unblocked_local` discharge that
  obligation for the scheduler. `serialS_clean` and `unblocked_reg`
  do so for the image. The remaining argument uses Krishnaswami's
  `HoldsL.of_agree` in `Run/Holds.lean`.
