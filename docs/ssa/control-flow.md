# From a CFG to a Hoare triple

[**Neel Krishnaswami**][notice] wrote the [original SSA calculi and proofs][source].
The adapters and proofs here are new Silmaril work. They connect the library's
MLIR and λRTL interpreters, region trees and machine steps to its
[typed Hoare logic](typed-hoare.md) for [open fragments](hoare-fragment.md).

An open region ends at its **first** transfer out of the chosen set of labels.
A jump to another block may finish this fragment while execution of the
function continues. A function contract additionally needs a calling
convention, argument and result decoding, and obligations such as restoring
the stack and preserving registers.

## Start with a transfer

The public namespace is `Silmaril.SSA.ControlFlow`. Choose the smallest
import you need. The generic imports have no machine dependency.

| Import suffix | What it supplies |
| --- | --- |
| [`Thms`][driver] | `Jump Args` pairs a label with arguments of exactly that label's type. A `BasicBlock` can jump with a trace or halt. `BlockSemantics.system` uses the existing [transition system][system] for a table of such blocks, a deterministic `Driver` or a native backend. |
| [`Native.Thms`][native] | `Native.mlir` sends edge arguments to the successor ahead of invariant inputs. `Native.rtl?` checks unique block keys, then passes the native packet and shared store. A missing RTL label is an open exit with the full store. |
| [`Regions.Thms`][regions] | `RegionParser` couples a `CFGLike` view with backend validity. `SemanticCFG.of` projects actual steps to label edges. |
| [`Hoare.Thms`][hoare] | `Window.fragment` lowers first exits and reachable halts to `Logic.Hoare.Fragment.Kernel.program`. A classifier can retain the trace and state or project a smaller observation. |
| [`Examples.Thms`][examples] | A conditional with two edges to the same block passes different SSA arguments. The RTL version writes a block parameter into the store. An executable address model branches between explicit PCs. |

`dispatch_iff` gives the exact success condition for `dispatch?`. The
computed address must be present, have exactly one binding, and the
reader must produce the destination's arguments. Failure declines the
translation. It makes no claim of a trap or undefined behavior.

`Native.mlir_run` preserves the native fuel count even for cycles.
`Native.rtl_entry` executes the entry separately. After the entry, one
unit of RTL fuel pays for a lookup, including the lookup that discovers an
open exit. `Native.rtl_exit` relates the unbounded cyclic semantics to
`FirstExit`. `Driver.run_map` transports all fuel budgets given a commuting
one-step map. One exhausted budget proves no divergence.
`Driver.diverges_iff` needs progress at every live packet.
`Native.mlir_diverges` discharges that obligation for the pure MLIR model.

## What a tree certificate proves

1. **Structure.** `RegionParser.parse` assigns outgoing edges to a proposed
   [tree][tree]. `parses_iff` checks backend validity, unique live labels,
   coverage and exact reconstruction. Flattening preserves the entry, internal
   and exit sets, and successor sets. `lift_flatten` also recovers the
   decorated tree when inactive nodes have no invisible edges. Edge-list
   order and multiplicity are outside this observation. Parent links are
   supplied by the caller. The existing [dominator witness][dom] can certify
   the shape separately.
2. **Execution.** `Tracks` requires every actual step from the invariant
   domain to follow a graph edge and to preserve the invariant if it stays
   inside. `parsed_step` locates that edge at a unique node. With
   `ClosedExits`, `first_exit_sound` bounds every first exit. Even a graph
   projected from steps can contain paths with incompatible witness states.
3. **Finite behavior.** `Finishes` requires well-founded internal execution
   from the start and progress at each reachable internal state. A halt
   counts as progress, so check its safety separately. With
   `DeterministicSteps`, `determines_exit` uses one actual exit to prove
   finiteness, uniqueness of the trace and state, and absence of competing
   halts. A nondeterministic block can both leave and loop.

## Compose a fragment

Choose an entry function into `w.Start` to establish membership in support.
Classify fallthrough as `.returned (.inl value)`, a nonlocal exit as
`.returned (.inr packet)`, and unsafe outcomes as `.trap`. The fragment
records possible nonprogress as `none`. This groups stuck and infinite
execution at the Hoare interface. The transition system distinguishes them.

`Window.wlp_fragment` checks every finite observation and rejects traps.
`Window.wp_fragment` additionally requires `Finishes`. The older
`Semantics.Region.wp` used inside `Window.pre` has the **liberal** meaning.
`Window.pre_of_tracks` suffices when the normal post holds at every allowed
exit and the halt post holds on every reachable halt.

* `partial_seq_iff` and `total_seq_iff` enter the sequel only on fallthrough.
  `Examples.seq_agree` permits replacing the SSA selector with the RTL or
  address fragment for every continuation and routing policy.
* `partial_link_iff` and `total_link_iff` also check the selected typed
  handler. `Jump (fun l => F (dest l))` is definitionally the existing
  `Kernel.Transfers F dest`. Linking dispatches once and keeps the initial
  input available to the postcondition.

## Execute two Explorer rows

The optional [x86 adapter][x86] accepts the Explorer's unchanged
`CFG.Row.Valid` certificates. `step_iff_exec` identifies retirement with
successful execution of a listed instruction at RIP when the bytes are
loaded. `tracks` additionally needs an invariant preserving executable
fetch while inside. The adapter uses Silmaril's handwritten `X86.Ext`
model and the interface's designated return address.

The [external client][client] uses [two certified windows of the pinned
GCC hello ELF][elf]. It sets RIP to the window entry, gives a witness for
each executable-memory premise, and proves the following for arbitrary
registers and any memory satisfying that premise.

| Window | Result |
| --- | --- |
| `0x10be` · `cmp rax, rdi` and `je` | `compare_path` gives the flags and the exit RIP. `compare_agrees` shows equality with the native SSA and RTL fragment observations for every routing policy. The input predicate is 64-bit register equality. The shared observation is the address, `0x10d8` if equal and `0x10c3` otherwise. Both fit in 32 bits. |
| `0x1160` · `endbr64` and `jmp` | `total_tail` proves total correctness for any sequel. The transfer escapes to `0x10e0` with the entire input state except for RIP. |

The client rejects a missing fallthrough and a proposed direct row for
`ret`, whose target depends on the stack. The [generic checks][checks]
also cover duplicate labels, malformed packets, unresolved addresses, a
loop with a possible exit, stuckness and a trapping sequel. These results
cover four instructions in two windows. They establish neither whole-ELF
validation nor hardware, loader, ABI or concurrency adequacy.

## Reproduce the checks

From the repository root with the pinned Lean toolchain, run the scoped
build, regression checks and [transitive axiom audit][audit].

```sh
set -eu
targets="+Silmaril.SSA.ControlFlow.Checks +Silmaril.Machine.Region.X86.ControlFlow.Thms"
make check CHECK_TARGETS="$targets"
lake build --wfail +Silmaril.Machine.X86.Ext.Lemmas.Defs \
  +Silmaril.Automata.Graph.RegionTree.Thms +Silmaril.Elf.Staged.Pinned.HelloGcc.Regions.Thms
lake env lean -DwarningAsError=true tools/ssa-control-flow/Audit.lean
node tests/ssa/krishnaswami/check_docs.cjs
```

Replay the closures in separate fresh kernels. The last client prints the
axioms of `total_tail` and `compare_agrees`. The allowed set consists of
`propext`, `Classical.choice` and `Quot.sound`.

```sh
lake env leanchecker --fresh Silmaril.SSA.ControlFlow.Checks
lake env leanchecker --fresh Silmaril.Machine.Region.X86.ControlFlow.Thms
scratch=$(mktemp -d)
lake env lean --root=tools/ssa-control-flow -DwarningAsError=true \
  -o "$scratch/Explorer.olean" tools/ssa-control-flow/Explorer.lean
LEAN_PATH="$scratch${LEAN_PATH:+:$LEAN_PATH}" lake env leanchecker --fresh Explorer
```

[notice]: ../../NOTICES/KrishnaswamiSSA/README.md
[source]: ssa-v2/current.md
[driver]: ../../Silmaril/SSA/ControlFlow/Thms.lean
[native]: ../../Silmaril/SSA/ControlFlow/Native/Thms.lean
[regions]: ../../Silmaril/SSA/ControlFlow/Regions/Thms.lean
[hoare]: ../../Silmaril/SSA/ControlFlow/Hoare/Thms.lean
[examples]: ../../Silmaril/SSA/ControlFlow/Examples/Thms.lean
[system]: ../../Silmaril/Semantics/Region/Semantic/Defs.lean
[tree]: ../../Silmaril/Semantics/Region/Tree/CFG/Thms.lean
[dom]: ../../Silmaril/Automata/Graph/RegionTree/Thms.lean
[x86]: ../../Silmaril/Machine/Region/X86/ControlFlow/Thms.lean
[client]: ../../tools/ssa-control-flow/Explorer.lean
[elf]: ../../Silmaril/Elf/Staged/Pinned/HelloGcc/Regions/Thms.lean
[checks]: ../../Silmaril/SSA/ControlFlow/Checks.lean
[audit]: ../../tools/ssa-control-flow/Audit.lean
