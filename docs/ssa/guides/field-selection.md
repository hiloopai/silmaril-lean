# Selecting a nullable field load

The [worked example](../../../Silmaril/Machine/FieldSelection/Example/Thms.lean)
compares two normalized compiler traces. A null pointer returns 7 without
reading memory. A live pointer reads a little-endian word eight bytes
past the base. The LLVM plan merges two registers with a PHI. The GCC
plan writes one pseudo-register on either branch, then copies it.
`Example.agree` proves equal projected results **and read spans** for
all block budgets when the input pointers and the four live bytes agree.
The remaining registers and memory can differ.

All APIs live under `Silmaril.Machine.FieldSelection`. Import the theorem
header of the desired topic. The Machine region can reuse both
[packed memory](../../../Silmaril/Machine/Memory/Agrees/Thms.lean) and
[SSA control flow](../../../Silmaril/SSA/ControlFlow/Thms.lean).
The [32-bit selection profiles](../../projects/compilers/instruction-selection.md)
supply the register file, constants, DAG seed and RTL assignments.

| API | Definitions | Theorems |
| --- | --- | --- |
| Byte contract and SSA join | [Defs](../../../Silmaril/Machine/FieldSelection/Defs.lean) | [Thms](../../../Silmaril/Machine/FieldSelection/Thms.lean) |
| LLVM-style load and PHI | [DAG.Defs](../../../Silmaril/Machine/FieldSelection/DAG/Defs.lean) | [DAG.Thms](../../../Silmaril/Machine/FieldSelection/DAG/Thms.lean) |
| GIMPLE to GCC-style RTL | [RTL.Defs](../../../Silmaril/Machine/FieldSelection/RTL/Defs.lean) | [RTL.Thms](../../../Silmaril/Machine/FieldSelection/RTL/Thms.lean) |
| Normalized traces | [Example.Defs](../../../Silmaril/Machine/FieldSelection/Example/Defs.lean) | [Example.Thms](../../../Silmaril/Machine/FieldSelection/Example/Thms.lean) |

## Byte and frame contract

A `Getter` names an input register, a nonnegative byte offset and a
32-bit fallback. `Input.di` holds 64-bit address words. `Input.si`
holds 32-bit words in a separate bank. Both banks use natural-number
indices. `Input.mem` is a shared `Machine.Memory` with a partial byte
reader. Only the SI file can change.

The SSA driver takes three steps from entry through one arm and a join.
The join receives the chosen word as a block argument and carries the
completed read as an observation. The normalized null edge counts as
one arm even if a native trace branches directly to the join.

- `Getter.readable_iff` characterizes success exactly. Fuel must be at
  least three. If the **entire** pointer word is zero there are no
  further premises. Otherwise let `a = p.toNat + offset`. Require
  `a + 4 ≤ 2^64` and a defined byte at each of `a` through `a + 3`.
- `Getter.run_iff` identifies the return and the read. The null outcome
  has the fallback and no read. On the live edge, the four bytes of the
  returned word in little-endian order agree with memory and the read
  is exactly `[a, a + 4)`.
- `loadSI_eq` relates target bitvector addition to mathematical
  addressing. The span guard excludes wraparound, including a final
  byte past the address limit. It restricts the model's domain.
  Selection emits no bounds-check instruction.
- `Getter.frame` permits replacing memory away from that span, including
  when a byte in the span is missing. The null edge permits arbitrary
  replacement. `Getter.run_congr` permits renumbering the input.
  `none` can mean insufficient fuel, a missing byte or an invalid range.
  The model gives no partial read trace on failure.

## Executing and projecting plans

A DAG recipe selects a constant and chained copy in the entry block.
The live block folds the byte offset into the load. Its local ports
are pairs of producer and result numbers.

| Consumer | Required producer and result |
| --- | --- |
| Load input chain | Entry (0, 0) |
| Copy input word | Load (1, 0) |
| Copy input chain | Load (1, 1) |
| Exit root chain | Copy (2, 0) |

A stale chain or swapped load ports cannot execute on the live edge.
The join reads the SI register for its actual predecessor.
`DAG.Recipe.run_select` reconstructs the complete final file, including
the unconditional fallback write on a live path.
`DAG.Recipe.image_frame` preserves registers outside the default,
loaded and result registers.

An RTL recipe tests the DI pointer. The live SET reads a MEM in SImode
at a PLUS in DImode, then writes the shared SI destination. The null
SET uses an immediate. Both paths execute the join SET on the updated
file. `RTL.Recipe.run_expand` identifies both writes in order.
`install_frame` preserves every other SI register. Equal destination
numbers are allowed. The order is sequential and branch-local.

`Plan.observe` reads the result register from the **executed** file
and retains the optional memory event. `Recipe.observe_select` and
`Recipe.observe_expand` prove that this projection equals the source
run. Neither plan interpreter calls the source getter.

## Using a supplied record

Construct a typed `Plan` or use `Lean.toJson` and `decode` with the
appropriate `Plan.recover?`. These are original JSON objects with the
field names in the definition headers. The two record types are
separate from the scalar CFG envelopes. Supply unique keys and exact
nonnegative integers. Keep indices and offsets below 2⁵³ with binary64
readers. Literals must fit in 32 bits.

Recovery extracts a candidate and compares the complete regenerated
plan by decidable equality. This checks the pointer used by the load,
the destinations, PHI or join inputs and every DAG port, including
on an unvisited arm. Decoding also compares the re-encoded JSON value
to reject unexpected attributes. A different valid offset or fallback
defines a different getter. Compare the recovered parameters with the
intended contract when validating a particular trace.

```lean
module
import Silmaril.Machine.FieldSelection.DAG.Thms

open Silmaril.Machine.FieldSelection

example {j : Lean.Json} {plan : DAG.Plan} {r : DAG.Recipe}
    (h : decode DAG.Plan.recover? j = some (plan, r)) (i : Input) (o : Observation) :
    plan.observe i 3 = some o ↔ r.getter.Produces i o := by
  rw [DAG.Plan.observe_recovered (decode_sound h), Getter.run_iff]
  simp
```

The [runnable client](../../../Silmaril/Machine/FieldSelection/Example/Checks.lean)
also checks the RTL implication, different scratch registers, an address
with zero low 32 bits, range boundaries, a hole and malformed plans.

## Reproduce the compiler example

Save this original source as `getter.c` in a scratch directory.

```c
#include <stdint.h>
struct Item { uint64_t tag; uint32_t field; };
uint32_t getter(const struct Item *p) {
    return p ? p->field : 7;
}
```

```sh
clang-19 -O1 -S -emit-llvm getter.c -o getter.ll
clang-19 -O1 -S -mllvm -stop-after=finalize-isel getter.c -o getter.mir
gcc -O1 -S -fdump-tree-ssa -fdump-rtl-expand getter.c
```

On x86-64 Linux, Clang 19.1.7 selected a full-width test of virtual
register 2, immediate 7 in register 3, a word load into register 0
and a PHI into register 1. GCC 14.2.0 expanded the GIMPLE PHI into
writes to SI pseudo 98, with DI base 99 and a final copy to register 0.
Register numbering can vary. The example starts after the pointer
live-in copy and ends at the designated word. The DAG ports express
ordering in this model. Finalized MIR no longer contains those chains.

## Limits and references

Trace normalization is manual. The proof applies to the normalized
plans. It does not certify a dump parser, the compilers, C or LLVM
object validity, alignment metadata, address provenance, physical
register aliases, flags, ABI transfers or machine code. A caller using
the C example must supply a valid aligned object on the live edge.
The byte reader itself allows unaligned addresses. The model omits
stores, volatility, atomics, speculation, concurrency, negative
displacements, arbitrary CFGs and general DAG scheduling. JSON text
parsing, duplicate-key detection and universal codec round trips are
outside the proof.

- [Neel Krishnaswami's SSA work](../../../NOTICES/KrishnaswamiSSA/README.md)
  and [Jad Ghalayini and Neel Krishnaswami, *The Denotational Semantics of SSA*](https://arxiv.org/abs/2411.09347).
  The reusable block driver and these compiler models are Silmaril developments.
- LLVM [SelectionDAG](https://llvm.org/docs/CodeGenerator.html#selectiondag),
  [getelementptr](https://llvm.org/docs/LangRef.html#getelementptr-instruction),
  [load](https://llvm.org/docs/LangRef.html#load-instruction) and
  [phi](https://llvm.org/docs/LangRef.html#phi-instruction).
- GCC Internals [SSA](https://gcc.gnu.org/onlinedocs/gccint/SSA.html),
  [Machine Modes](https://gcc.gnu.org/onlinedocs/gccint/Machine-Modes.html),
  [Registers and Memory](https://gcc.gnu.org/onlinedocs/gccint/Regs-and-Memory.html)
  and [Side Effects](https://gcc.gnu.org/onlinedocs/gccint/Side-Effects.html).

## Check the library

```sh
make check CHECK_TARGETS=+Silmaril.Machine.FieldSelection.Example.Checks
lake env lean -DautoImplicit=false -DwarningAsError=true Silmaril/Machine/FieldSelection/Example/Checks.lean
lake env leanchecker --fresh Silmaril.Machine.FieldSelection.Example.Checks
```

The client audits all 24 public theorems for transitive axioms.
Concrete execution examples use kernel reduction. JSON regressions
and compiler invocations are separate executable checks.
