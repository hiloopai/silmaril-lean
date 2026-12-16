# Instruction selection in two 32-bit IRs

Use `Silmaril.SSA.SelectionDAG.Thms` for pattern matching on shared
producers and `Silmaril.SSA.GimpleRTL.Thms` for expansion of assignments
into register effects. Each imports the common
[block interface](../../../Silmaril/SSA/Selection/Defs.lean) and
[CFG laws](../../../Silmaril/SSA/Selection/Thms.lean). Neither imports
the other. These original models describe small abstract targets.

For a full-width pointer guard, a chained load and a PHI or RTL merge,
see the [nullable field example](../../ssa/guides/field-selection.md).

## LLVM SelectionDAG

[Definitions](../../../Silmaril/SSA/SelectionDAG/Defs.lean) ·
[Theorems](../../../Silmaril/SSA/SelectionDAG/Thms.lean) ·
[Branch and record client](../../../Silmaril/SSA/SelectionDAG/Checks.lean)

`DAG Op` is a topologically ordered node table within one block.
`DAG.result? producer port` reports the result type or `none`. A node
number used as an operand selects a port according to the operand's role.

| Producer | Inputs | Result 0 | Result 1 |
| --- | --- | --- | --- |
| Implicit node 0 | None | Entry chain | — |
| `liveIn reg` | Incoming register snapshot | i32 | — |
| `constant value` | Word literal | i32 | — |
| `compute op` | Earlier i32 producers | i32 | — |
| `copyToReg chain value reg` | Latest chain, earlier i32 producer | New chain | Glue |

Explicit nodes start at 1. A producer can have multiple users. The exit
consumes `root`, the final chain, and optionally `glue`, port 1 of the
copy immediately preceding it. A chain imposes write order. Glue also
requires adjacency in the supplied schedule. A live-in after a copy
still reads the block's original input. Only copies update outgoing
registers.

`DAG.select` replaces a flag-free `add x x` by `shl1 x`. Distinct
producer numbers select `addRR x y`, even when their values coincide.
`Op.eval_select` proves the arithmetic rule modulo 2³².
`Op.inputs_select` proves that dropping the duplicate input preserves
every per-input check. `DAG.result_select`, `DAG.valid_select` and
`DAG.execute_select` preserve port types, admission and the optional
outgoing file respectively. Use `eval` and `execute` for checked runs.
The recursive helper `evalFrom` assumes a checked schedule.

The client doubles register 0 and saves its original value to register 1
with a second chained copy. A zero result branches to the saved word.
Input 7 returns 14. Input 2³¹ wraps to zero and returns 2³¹.

## GCC GIMPLE to RTL

[Definitions](../../../Silmaril/SSA/GimpleRTL/Defs.lean) ·
[Theorems](../../../Silmaril/SSA/GimpleRTL/Thms.lean) ·
[Loop and record client](../../../Silmaril/SSA/GimpleRTL/Checks.lean)

`Assign` models unsigned GIMPLE assignments after SSA destruction.
Variables map one-to-one to 32-bit SImode pseudo-registers. Operands
are registers or word literals. `Assign.expand` builds a single
`SetSI` with an RTL expression `Rtx`.

| GIMPLE RHS | RTL RHS |
| --- | --- |
| Copy | `atom` |
| Sum | `plusSI` |
| Product with literal 2 on the right | `ashift1SI` |
| Other product | `multSI` |

`Assign.step_expand` proves equality of register effects for any incoming
file, including an aliased destination. `Assign.reads_expand` preserves
the ordered register reads and `Assign.dst_expand` the sole write.
`SetSI.frame` leaves every other register unchanged. `execute_expand`
lifts the rule to a list of assignments in program order.

The client doubles an initial 2³⁰ in place and counts iterations.
It takes the back edge once and returns 2 on the third block step.

## Control flow and observations

`Selection.CFG B` lists blocks with body type `B` and a jump, zero test
or register return. Block labels are zero-based list indices. Entry is
0. The caller supplies a total file `Nat → BitVec 32`. Each step executes
one body, then reads the updated file for the exit. `CFG.lower` maps
bodies and retains exits and block order.

`driver_select` and `driver_expand` establish equality of the existing
[SSA control-flow drivers](../../../Silmaril/SSA/ControlFlow/Thms.lean).
This gives the same next label and full register file on each jump, the
same word on return and the same undefined steps. `run_select` and
`run_expand` apply at every starting label, file and fuel budget,
including loops. A missing label, rejected body or exhausted budget
yields `none`. A single such result cannot establish divergence.
`valid_select` and `valid_expand` preserve and reflect whole-CFG checks.

The library's [SSA work](../../ssa/guides/ssa.md) includes Neel
Krishnaswami's SSA calculus and its development with Jad Ghalayini.
The reused API here is the representation-independent
`SSA.ControlFlow.Driver`. GCC RTL and the library's λRTL have separate
syntax and semantics.

## Portable records

Each topic exports `source` and `selected` profiles. Use `decode` on
a `Lean.Json` value, lower the resulting CFG and use `encode` to emit
the target record. The following client uses the GCC header.

```lean
open Silmaril.SSA

def expandRecord (j : Lean.Json) : Except String Lean.Json := do
  let g ← GimpleRTL.source.decode j
  return GimpleRTL.selected.encode (Selection.CFG.lower GimpleRTL.expand g)
```

For the DAG use `SelectionDAG.source`, `SelectionDAG.selected` and
`SelectionDAG.DAG.select`. Both linked clients include complete JSON text
inputs, run the lowered programs and test source and selected records.

| Profile | `format` | Block `body` |
| --- | --- | --- |
| DAG source | `silmaril.dag.i32.v1` | Object with `nodes`, `root` and `glue` |
| DAG selected | `silmaril.selected.i32.v1` | Same layout with machine opcodes |
| GIMPLE source | `silmaril.gimple.u32.v1` | Array of assignments |
| RTL selected | `silmaril.rtl.si.v1` | Array of objects with `dst` and `rhs` |

The envelope contains `format` and a nonempty `blocks` array. Each block
has `body` and `exit`. An inductive constructor is a one-key object
whose value names its arguments, e.g. `{"ret":{"reg":1}}`. Absent glue
is JSON `null`. All indices are natural numbers. Use exact integers
and keep indices below 2⁵³ when exchanging records with binary64 readers.
Literals must lie in [0, 2³²). Require unique keys before constructing
the JSON value.

`Profile.decode_valid` proves that accepted values pass all body and
label checks and compare equal to their re-encoding under Lean's JSON
comparison. The decoder rejects unknown fields, wrong profiles and
unsupported tags. Every branch arm and unreachable block is checked.
The theorem concerns the decoded value. Text parsing, duplicate-key
detection, the JSON comparator and universal serialization round trips
have no correctness proof here.

## Scope and references

No compiler dump reader, compiler invocation, equivalence to a compiler
implementation, machine encoding, profitability claim or scheduling
algorithm is provided. Both profiles exclude memory, calls, traps,
flags, vectors, other widths and physical register allocation. The DAG
also excludes poison, undef, legalization, token factors, general
multi-result operations and arbitrary glue groups. The GCC model excludes
PHIs, signed overflow, subregisters, parallel effects, clobbers and
target-specific constraints. The abstract targets permit the listed
operand combinations.

- LLVM [Code Generator, Instruction Selection](https://llvm.org/docs/CodeGenerator.html#instruction-selection-section)
  and [Language Reference, add](https://llvm.org/docs/LangRef.html#add-instruction).
- GCC Internals [GIMPLE_ASSIGN](https://gcc.gnu.org/onlinedocs/gccint/GIMPLE_005fASSIGN.html),
  [Machine Modes](https://gcc.gnu.org/onlinedocs/gccint/Machine-Modes.html),
  [Arithmetic](https://gcc.gnu.org/onlinedocs/gccint/Arithmetic.html) and
  [Side Effects](https://gcc.gnu.org/onlinedocs/gccint/Side-Effects.html).
- [RFC 8259 §§4–6](https://www.rfc-editor.org/rfc/rfc8259#section-4)
  for JSON objects, arrays and numbers. The formats above are Silmaril's own.

## Run and verify

Run these commands from the repository root with the pinned toolchain and dependencies.

```sh
make check CHECK_TARGETS='+Silmaril.SSA.SelectionDAG.Checks +Silmaril.SSA.GimpleRTL.Checks'
for topic in SelectionDAG GimpleRTL; do
  lake env lean -DautoImplicit=false -DwarningAsError=true Silmaril/SSA/$topic/Checks.lean
  lake env leanchecker --fresh Silmaril.SSA.$topic.Checks
done
```

The clients check the concrete branches and loops in the kernel and audit
the public theorems transitively against the three approved Lean axioms.
The executable JSON checks supply regression coverage only.
