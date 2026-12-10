# Unbounded Forsp in Forsp

One fixed [Forsp program](Defs.lean) takes a quoted guest configuration.
It runs until the guest returns or faults, and can run forever. After
interpreting the administrative words and decoding the return, its
[open interaction tree](Tree.lean) equals the guest's entire weak tree.
In particular, clients may choose how to answer each request *after*
the interpreter has been verified.

## Try it

From the repository root, run the [executable checks](Checks.lean).
Only the host receives fuel.

```sh
lake build --wfail +Silmaril.Calculi.ForspMetaTree.Checks
lake env lean --stdin <<'LEAN'
import Silmaril.Calculi.ForspMetaTree.Examples
open Silmaril.Calculi
#eval match ForspMetaTree.Demo.reference 30000 ForspMeta.Demo.factorial with
  | .ok (some (.done st)) => some st.world.output
  | _ => none
def choices (fuel : Nat) (enabled : Bool) :=
  (ForspMetaTree.Demo.choices fuel enabled).map fun
    | some (.done s) => ("done", some s.world)
    | some (.error _ s) => ("fault", some s.world)
    | _ => ("unfinished", none)
#eval choices 0 false
#eval choices 400 false
#eval choices 400 true
LEAN
```

The recursive guest prints 120. With no host transitions the observer
reports one unfinished path. With 400 transitions the disabled primitive
has no paths, and the enabled one can finish in world 1 or fault in world 2.
Replace the factorial source with `"(read car print) (17) (unused)"`
to read and print 17. [Examples](Examples.lean) uses the shared reader.

`runHost g h fuel c` returns the actual host result. On `.more d`, resume
with `Forsp.run ForspMeta.rules (ForspMeta.handler g h) extra d`.
On completion, `ForspMeta.decode` reads the singleton stack. Checks
cover resumption at the last transition of a fixed-point factorial,
I/O, dynamic computation and force, a fault with an updated store,
self-application, two layers of self-interpretation and a Lisp guest.

## The program and its effects

After `quote` loads the guest, the remaining Forsp code has the shape
`0 (swap …) bury third $fn fn`. The ellipsis stands for the *same*
[dispatch block](../ForspMeta/Program.lean) as in the bounded interpreter.
Zero occupies its unused counter slot. A live transition calls the loop
thunk again. The loop's first pair has label 1 to identify it in the
proof. Instruction fetch ignores this label.

The host uses the existing [data operations](../ForspMeta/Defs.lean).
The only external operation in `forward` is a well-formed `invoke`.
It passes the primitive and guest store to the handler and pushes the
reply as data. The Forsp code handles all four actions, including dynamic
code and faults. The host has no primitive for interpreting a guest
instruction. For deterministic replies, `forward_id` identifies the
forwarding handler with the handler used by `runHost`. Runtime modules
need neither Elgot iteration nor proof imports.

## What Lean proves

Build the [public statements](Thms.lean) and the optional modules for
[programs as Kleisli arrows](Kleisli.lean) and [Lisp composition](Composition.lean).
Replay the proofs with the kernel checker.

```sh
lake build --wfail +Silmaril.Calculi.ForspMetaTree.Composition +Silmaril.Calculi.ForspMetaTree.Kleisli
lake env leanchecker --fresh Silmaril.Calculi.ForspMetaTree.Kleisli
lake env leanchecker --fresh Silmaril.Calculi.ForspMetaTree.Composition
```

| Result | Contract |
| --- | --- |
| `hide_eq_map`, `internal_eq` | Folding the host tree into the guest alphabet gives the guest tree with each leaf mapped through `encode`. Decoding recovers the tree itself, including every reply continuation and silent divergence. |
| `internal_view`, `equiv_iff`, `internal_append` | The input may be the portable view of any lawful storage implementation. Self-interpretation preserves and reflects open equivalence and respects sequencing at a quotation boundary. |
| `reaches_iff`, `returns_iff`, `mayBlock_iff`, `mayDiverge_iff` | For any [primitive relation](../ForspITree/Observe.lean), observations of the decoded tree coincide with guest prefixes up to silent steps, terminal runs, reachable stuck states and infinite paths, respectively. |
| `host_runs_iff`, `runHost_iff` | All finite terminal runs of the raw host are exactly the encodings of finite terminal guest runs. The former theorem admits arbitrary partial, nondeterministic primitives. The latter uses the executable handler. |
| `host_diverges_iff`, `omega_diverges` | With a total deterministic handler, raw host divergence is equivalent to guest divergence. Self-application runs forever. |
| `typed_adequacy` | Erased simply typed code on related inputs has a unique finite host outcome. The guest environment and stack represent the typed denotation. |
| `denoteConfig_start`, `denoteConfig_twice`, `fold_internal`, `fold_value` | The simulation holds in every lawful complete Elgot monad `m : Type → Type v`. It composes through two interpreters and recovers the [untyped value computation](../ForspElgot/Defs.lean) with its residual store and possible fault. |
| `semantics_eq`, `fold_semantics` | The self-interpreter defines the same functor from delimited programs to open-tree Kleisli arrows as direct execution. Postcomposing with a handler's fold recovers its direct Elgot functor. |
| `observes_iff`, `lisp_iff`, `lisp_reaches_iff` | A terminal observer composes with the host decoder. For any Lisp profile, the inner [Lisp interpreter](../ForspLisp/README.md) still takes a Lisp step budget. The outer program needs no intermediate Forsp budget. |

## How the proof handles recursion

1. [Group host transitions](../../Proofs/Calculi/ForspMetaTree/Grouping.lean)
   up to the next call of the loop thunk or a final return. Elgot
   [partitioning](../../Semantics/Elgot/Partition/Thms.lean) preserves the
   meaning of the complete iteration.
2. [Interpret a finite block](../../Proofs/Calculi/ForspMetaTree/Blocks.lean)
   including every possible reply. [One round](../../Proofs/Calculi/ForspMetaTree/Loop.lean)
   reuses `ForspMeta.walk_tick` for the guest instruction cases.
3. A joint state consists of the guest configuration and the extra saved
   host environments. A single effectful computation projects to both
   loop bodies. [`iter_of_span`](../../Proofs/Calculi/ForspMetaTree/Iteration.lean)
   lifts those projections through iteration by uniformity and naturality.
   This avoids assuming that the unfolding equation has a unique solution.
4. Specialize to [open trees](../../Proofs/Calculi/ForspMetaTree/Tree.lean)
   and to [sets of replies](../../Proofs/Calculi/ForspMetaTree/Operational.lean).
   The latter connects the two independent operational machines.

Symbols need decidable equality. Worlds, allocation rules, data and primitive
types are arbitrary. Equality in the [weak model](../ForspITree/README.md)
forgets elapsed silent steps. The raw host has a larger event alphabet and
can accumulate saved frames. There is no uniform host fuel or space bound
here. For arbitrary partial or branching relations the infinite-path and
blocking theorems concern the folded tree. Use the
[bounded interpreter](../ForspMeta/README.md) for an exact guest step limit
and a sufficient host budget.
