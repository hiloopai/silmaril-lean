# BNIL to VeIR forward simulation

The [public theorems](../../../Silmaril/Machine/BNIL/VeIR/Thms.lean) relate
[the executable BNIL interpreter](../../../Silmaril/Machine/BNIL/Defs.lean)
to [the typed LLVM interpreter](../../../Silmaril/Machine/BNIL/VeIRCore.lean).
They quantify over a program, memory layout, list of invocations, trace
capacity and instruction budgets. Execution starts with empty source memory
and trace. This matters even with no calls. For example, if the source starts
with byte 42 at address zero, it retains that byte across an empty invocation
list, while the freshly allocated target starts with an unwritten byte. The same [`VeIR.lower`](../../../Silmaril/Machine/BNIL/VeIR.lean)
result `m` goes to both `VeIRCore.exec` and `VeIR.print`.

```lean
import Silmaril.Machine.BNIL.VeIR.Thms
open Silmaril.Machine.BNIL

#check VeIR.runInvocations_ok
#check VeIR.runInvocations_trap
#check VeIR.successful_wire
#check VeIR.trap_wire
#check VeIR.lower_of_checks
```

## What the theorems guarantee

Assume `VeIR.lower p layout calls cap = .ok m` and the bounds below. Write
`r` for the result of `runInvocations p layout calls {} sourceFuel`.

| Source outcome | `VeIRCore.exec m fuel >>= VeIRCore.decodeWire layout calls cap` |
| --- | --- |
| `.ok result` | `.ok (false, result.returns, VeIRCore.expectedSnapshot layout result.state.memory, result.state.trace)` |
| Semantic error | `.ok (true, returns, bytes, events)` for some decodable fields |
| Instruction budget exhausted | No forward-simulation claim |

The snapshot includes each region in declaration order and every byte within
it in increasing address order. `none` distinguishes an unwritten byte from
any initialized value. Events retain order, the full invocation tag, operation,
address, width and payload. A source exception erases all state, so only the
trap flag is observable on failure. Explicit traps, undefined locals, unwritten
reads and out-of-bounds accesses are semantic errors. The theorem excludes the
source string `"instruction budget exhausted"`. Static rejection occurs before
the simulation starts.

`successful_wire` and `trap_wire` prove a stronger fact about target errors.
Every target budget gives either the same successful raw wire or the specific
VeIR instruction exhaustion error. In particular, no modeled LLVM error can
arise earlier on one of these runs.

## Admission and resources

* `Program.validate` checks the executable scalar, block, phi, slot, memory and
  call signatures. [Validation](../../../Silmaril/Proofs/Machine/BNIL/Validation.lean)
  derives the facts for individual instructions from this checker. Layouts
  have positive-sized, disjoint, nonwrapping regions. An access must fit entirely
  in one declared region, including when adjacent regions touch.
* [Static call expansion](../../../Silmaril/Machine/BNIL/VeIRScope.lean)
  starts at the requested invocations and traverses all call sites in each
  expanded function. Calls and tail calls require an acyclic graph there.
  The checker rejects a repeated ancestor, an invalid target, exhausted
  expansion depth, a bad root arity or an out-of-range activation slice.
  A recursive tail call in an unreachable block of an expanded function
  therefore fails admission, even when a particular source run returns
  normally. Ordinary CFG back edges impose no acyclicity or unrolling
  restriction.
* The [arena layout](../../../Silmaril/Machine/BNIL/VeIRConfig.lean) reserves
  the flag, one word per invocation, one word per snapshot byte, the count,
  three words per trace entry, then two words per local for every possible
  active frame. The number of i64 cells must be less than `2^60`. Byte sizes
  therefore fit below `2^63`, and all dynamic element offsets are nonnegative
  signed i64 values. Fewer than `2^55` invocations leave nine low header bits
  for operation and width. The full tag comes from the indexed invocation.
* Assembly checks block labels and SSA definitions for uniqueness.
  [Admission](../../../Silmaril/Proofs/Machine/BNIL/Admission.lean) proves
  that the source, site and resource checks plus distinct generated block
  labels suffice for lowering. The compiler generates distinct SSA names.
  No static check executes either program or compares their observations.
* A successful run needs `result.state.trace.size ≤ cap`. For a trap, use
  `calls.length * sourceFuel ≤ cap`. This also suffices on success by
  `VeIR.trace_bound`. Each invocation receives a fresh source budget and
  each source step adds at most one event. Below this bound a full trace can
  trigger the target capacity guard. Its flag alone cannot establish a source trap.
  The boundary probe stores byte 42 at the maximum UInt64 address and returns
  7 in two steps. Capacity one preserves the successful result and one event.
  Capacity zero takes the guard, outside the theorem. Neither a partial store
  nor any other post-error observation is specified in that case.
* The sufficient target budget [`VeIR.fuelBound`](../../../Silmaril/Machine/BNIL/VeIRFuel.lean)
  is `(3 + calls.length * (1 + 5 * sourceFuel)) * VeIRCore.blockCost m`.
  Entry, initialization and exit take one block each. Each invocation has one
  setup block. An iteration takes at most four guard blocks and one commit,
  including the appropriate phi edge or call transfer. The maximum body length
  plus one counts the terminator. This conservative bound requires no target run.

## Runtime costs

This version emits per-site byte operations in a flat i64 arena. It supersedes
the older shared byte-loop description in the general varint replay guide.
Static expansion can grow with the number of call paths. Scalar templates
also inline repeated operands. For example, define `E(0) = 1` and
`E(n+1) = shl(1, E(n))` at width 64. Even in `select(true, 7, E(n))`, safe
speculative shifts can duplicate the count expression exponentially. The
unchosen arm cannot raise a source trap. Its instructions still contribute to
code size and target cost. A fixed interpreter limit such as five million
instructions cannot cover all one-step source runs. Replay uses the bound
computed from the actual module. The logical bounds do not guarantee that
the host has sufficient memory, stack space or time to build or run every
admissible graph.

## Proof structure

1. [Source](../../../Silmaril/Proofs/Machine/BNIL/Source.lean) unrolls the
   actual source loops and relates the frame, saved callers and fuel to a
   recursive execution equation.
2. [Typed templates](../../../Silmaril/Machine/BNIL/VeIRPlan.lean) lower
   directly to LLVM operations. Speculative scalar computations use initialized
   backing values and safe shift counts. A lazy select propagates only the
   chosen arm's definedness. All phi operands and flags are read before writes.
   The LLVM evaluator has no dependency on the source interpreter.
3. [Step](../../../Silmaril/Proofs/Machine/BNIL/Step.lean) proves that
   each source step advances the emitted graph while preserving the active
   frame, the suspended stack and the observations. [Run](../../../Silmaril/Proofs/Machine/BNIL/Run.lean)
   and [Invocations](../../../Silmaril/Proofs/Machine/BNIL/Invocations.lean)
   compose these steps by induction on fuel and the invocation list.
4. [Graph](../../../Silmaril/Proofs/Machine/BNIL/Graph.lean) sends the
   constructed paths through actual LLVM instruction and terminator steps.
   [Simulation](../../../Silmaril/Proofs/Machine/BNIL/Simulation.lean) starts
   from allocation and an empty target state, then proves the wire and decoder
   conclusions. The public results require no target path or successful
   execution hypothesis.

## Reproduce

From the repository root with Elan, Git, Python 3.10+ and a C toolchain, run

```sh
tools/bnil-varint/veir/check.sh
tools/bnil-varint/veir/replay.sh --bootstrap
```

The first command builds a clean proof closure with warnings as errors and
[audits axiom dependencies](Audit.lean). The permitted set is `propext`,
`Classical.choice` and `Quot.sound`. [Kernel examples](../../../Silmaril/Proofs/Machine/BNIL/Examples.lean)
include a 38-block translation with a loop, phi, lazy select, call, tail call,
two invocations and cross-endian memory. Two returns of `0x3412`, two initialized
and two unwritten bytes, and three ordered events are proved. A separate
example proves a semantic trap. The maximum-address example proves successful
lowering, a one-byte snapshot and the precise one-event bound. Rejection tests
cover recursion in live and dead blocks, an incomplete
phi, overlapping regions, bad arity and excessive allocation.

The second command verifies the [fixture hashes and backend pin](../fixtures/PROVENANCE.md),
builds the native replay driver, checks the full typed result against BNIL,
prints that same CFG, and compares every returned i64 with the pinned
[VeIR interpreter](https://github.com/opencompl/veir/tree/e1680c0413286d7d85b54c48359bd498d6b6bbf1).
It checks the exact inventory of 111 fixture trials and 15 additional probes.
Missing, renamed and extra cases are negative tests. Comparing all raw words
on a trap tests serialization and external execution. Only the flag is part
of semantic trap equivalence. The suite also checks malformed wires, invalid
inputs, both fuel errors and trace overflow. Use `VEIR_ROOT` for
a clean pinned checkout or an unused bootstrap directory and `BNIL_JOBS` to
control parallel replay. The default checkout is `/tmp/veir-tools`.

This is a theorem about BNIL and the modeled typed LLVM fragment. Binary Ninja
lifting, machine-code accuracy, real hardware behavior, serialization, parsing
and the external VeIR interpreter are outside the proof. The external replay
provides finite regression evidence. The preserved draft-builder lemmas live
outside the runtime import closure.
