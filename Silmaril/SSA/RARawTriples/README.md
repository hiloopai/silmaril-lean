# Raw release/acquire triples for Neel Krishnaswami’s SSA semantics

**Neel Krishnaswami** wrote *ssa-v2*, the machines, assertions and proof rules used here.
The source is pinned at `80df7eaef18731316a51ccf036a32b6eb662b033`, with
`lean/` tree `5f1180ec3dd48029f7b7350435f90ed3260acfcc`. See the
[attribution and publication notice](../../../NOTICES/KrishnaswamiSSA/README.md).
The source discusses the two gaps in `notes/lab-assertions-par.md` §9.4 and
`notes/lab-assertions-lean.md`. The constructions, whole-tree proofs, named
parallel rule and counterexamples in this topic are new Silmaril contributions.
The [pinned port](../Krishnaswami/) retains its original statements.

## Use the results

Import [Thms.lean](Thms.lean) for the theorems, or [Defs.lean](Defs.lean)
for the translation and assertions. The new namespace is
`Silmaril.SSA.RARawTriples`. The original declarations are in `SSA`.

```sh
lake build --wfail +Silmaril.SSA.RARawTriples.Thms
```

```lean
import Silmaril.SSA.RARawTriples.Thms

open Silmaril.SSA.RARawTriples

#check heap_triple_exact
#check heap_par
#check raLocks_par
#check cells_par_start
#print axioms cells_par
#print axioms dynamicRelease_not_par
```

## Heap programs on separate parts

`lower τ c` uses `Tree.mapSig` on the whole heap tree. Reads, writes and
allocation use view key `τ`. Choice keeps both Boolean branches. The reply
bijection converts a raw write’s unit result to the heap’s tick. Trees can
contain arbitrary continuations, loops or bottom.

| Source program | Single tree | Two threads |
| --- | --- | --- |
| No `free` anywhere in the tree | `heap_triple_exact` | `heap_par_exact` |
| All heap operations, including `free` | `heap_triple` | `heap_par` |

The precondition `pre τ P` means that some heap in `P` is represented exactly
by `RA.scA`. The part has one view cell and the heap’s histories. Its view is
at their last messages. `scA_nonempty_iff` characterizes realizability
exactly by `h.val τ = none`. The key can occur as a stored value.
`initial_wf`, `initial_sc` and `initial_join` construct compatible parts.

The exact postcondition `post τ Q` preserves the return and the entire heap
assertion. The single-tree exact rule needs neither tree nor assertion support
premises. On the fragment without free, lowering is injective and reflects
finite support up to the thread name. A tree without finite support cannot
step in the source run semantics. An exit of a triple witnesses a finite
support for its postcondition.

The all-operations rule requires finite support of the tree only. A logical
free writes zero. `retiredPost τ Q` keeps the live heap exact and permits
additional current histories with last value zero. It does not record when
they were retired. Allocation is fresh for the full store, so this
interpretation can exclude reuse of a freed address. A free and a write of
zero have the same target label, so the injectivity argument does not apply.

**Why the weaker postcondition matters.** `history_reaches` proves that
every existing history key survives every finite raw RA execution, even with
CAS, join and fork. `heap_free` deletes the only heap cell.
`heap_free_retired` transports this triple. `free_not_exact` exhibits an
exiting translated write that cannot meet the exact empty-heap postcondition,
even up to private-name renaming.

For parallel composition the trees and postconditions have finite support,
as in Krishnaswami’s typed-thread rule (§10.3(f)). Use `heap_thread` or
`heap_thread_exact` with `SSA.raW_par` to mix the two policies. The separating
conjunction requires disjoint cell domains and a well-formed union. A name
stored as a value can be shared. The proof removes the frame using
`raW_localAct`, matches the actual reply and binder of each step on the
part, and coinductively transports `Machine.Safe`. It applies to semantic
triples without requiring a particular derivation by assertion rules.

## Named locks

`raLocks_triple` and `raLocks_par` lift typed threads in `raLockM` to
`Machine.lockMachine (raLocks …)` with its own scheduler. The shared
`LockInv` occurs in both the precondition and the postcondition. In addition
to the source registry’s injectivity and the thread rules, supply the following.

1. A common finite set `K` containing the supports of the registered families.
2. `determinesReply` for each family. A discrete index suffices.
   `determinesReply_of_inhabited` applies using `RA.viewLock_one` when
   the resource is realizable.
3. `Machine.Acts (staticFamilies K)` on each thread. Every take or exhale
   argument in every continuation has support in `K`. No such bound is
   imposed on memory operands, fresh views, or the contents of lock resources.

`static_memOp`, `static_withLock` and `supports_withLock` help discharge the
tree premises. `supports_raLockInv` covers any free-lock set. The proof
extends `raLock_safe_par` to **all** faults and exits of the original machine.
Fresh swaps send moved names in `K` outside `K`. If both the original and
renamed subtree obey the bound, every sensitive family remains fixed. This
lets the proof freshen a run while preserving dispatch and the restricted
exit outcome. No global `Locks.Closed` or change to the scheduler is needed.

**Checked example.** `cells_par` puts two write/read critical sections on
the same lock. On exit each thread returns its own written value and a
new view key. `cells_par_start` constructs the initial shared history and
free lock for four distinct keys.

**Why registry support alone fails.** `viewOnly_names` gives an inhabited
lock supported by one key. Start with this lock held and its key absent
from the current store. `dynamicRelease_thread` forks and exhales a family
computed from the private reply. The key is a legal fresh reply. In the
lock machine this exhale releases the registered lock. The invariant now
requires that key to be public, but it is bound in the exit outcome.
`dynamicRelease_not_par` refutes the resulting triple even with
`idle_thread` as partner and any thread postcondition. This refutes dropping
the action restriction altogether. It does not establish that this specific
bound is the only possible discipline.

## Source map and limits

Paths below are under `lean/SSA/` at the pin. The [coverage ledger](../../../docs/projects/compilers/ssa-v2/assertions.md)
tracks the wider project.

| §9.4 | Source foundations | Role here |
| --- | --- | --- |
| (a–b) | `Model/RACurrent.lean`, `Model/RAModel.lean`, `Par/Sub.lean` | Use `WF`, `Current`, `WStore`, locality and preservation. A view can become stale when another thread writes. |
| (c) | `Model/HeapMachine.lean`, `Model/RAModel.lean`, `Tree/MapSig.lean` | Extend the one-action triples to whole heap trees and separated interleavings. |
| (d) | `Model/RALock.lean`, `Par/Take.lean`, `Par/Lock.lean`, `Par/Safe.lean` | Use the original critical section and safety proofs. Generalize the renaming arguments of `Run/Equivariant.lean`, `Run/Names.lean` and `Run/ComposeEnd.lean`. |
| (e) | `Par/Nest.lean`, `Model/RARefine.lean` | Apply the existing parallel rule on separate parts. No theorem here asserts sequential consistency for unguarded sharing. |

`Machine.Triple` is partial correctness in every compatible frame. A held
lock can block. These results give no fairness, termination, outcome
equality, or reverse simulation. The critical section changes the thread
key on release. Keeping the same view key, representing a lock by a
memory location, and validating a CAS loop are separate questions. See the
[Std bridge](../RAModelBridge/Thms.lean) for the distinct SSA development.

Krishnaswami compares his model in §9.5 with Y. Dvir, O. Kammar and O. Lahav,
*A Denotational Approach to Release/Acquire Concurrency* (ESOP 2024).
The triples here use his raw machine. They make no identification with that
denotational model, Linux, glibc or the Sail memory models.
