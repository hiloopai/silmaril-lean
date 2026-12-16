# Resident Forsp on WebAssembly

The [layout](Defs.lean) is shared by the decoder, loader and interpreter.
The [address theorems](Thms.lean) cover the memory32 bounds, initial zero
image, growth and access to both slots of a published node. An extent
invariant says nothing about what objects the bytes represent.

## Design decision

Generate one Core Wasm interpreter per configuration. Load each program
as data. Use the same representation for executable and quoted objects,
including pairs constructed at run time. The semantic target is the
[shared Forsp machine](../../../Calculi/Forsp/Machine.lean) and its
[independent transition and run relations](../../../Calculi/Forsp/Spec.lean).

| Approach | Main proof obligation |
|---|---|
| Interpret Forsp in resident Forth bytecode | Relate an additional interpreter's bytecode paths, operand stack and heap provider calls to each Forsp transition. A multi-field update needs an atomicity argument across calls. |
| **Emit checked commands** | Prove the selected plan and safety of graph operations. Reuse Core [command reflection](../ForthEngine/Step/Reflection/Thms.lean), [allocation](../ForthEngine/Room/Defs.lean) and [loop laws](../ForthEngine/Run/README.md). |
| Write SSA and validate translation | The [certified integer fragment](../../SSA/Fragment/Defs.lean) suits numeric helpers. Growth, mutable memory and table calls need additional semantic certificates. Wasm type validation alone cannot prove a translation correct. |

The [existing Wasm lowering](../ForspWasm/Defs.lean) targets Forsp.
For deployment in the other direction, retain the ten signatures of
[Core assembly](../ForthEngine/Module/README.md), typed imports, private
reference table and explicit initializer. This allows one basic-command
comparison to extend to repeated [Core sessions](../ForthEngine/Session/Thms.lean)
and [Component sessions](../../Component/ForthEngine/README.md).
Connect the semantics to the exact module recovered by decoding the
emitted bytes. Each of these links needs a proof for the Forsp bodies.

## Memory and identity

The four header cells hold the active code or forced handle, stack depth,
frame depth and exclusive heap end. The first 32 opcode/immediate slots
hold control registers and the nil sentinel at zero. Handle zero also
denotes the empty environment. A heap handle is an even slot from 32
up to the exclusive end. Its fields are the opcode and immediate at
that slot followed by the opcode and immediate at the next slot.

| Tag | x | y | z |
|---|---|---|---|
| symbol | exact atom ID | | |
| data | Int64 low bits | high bits | |
| pair | car | cdr | logical ID |
| closure | body | captured bindings | logical ID |
| native / linked primitive | native code / import ordinal | | |
| binding | atom ID | value | previous binding |
| output / input | value | previous output / next input | |

Use 0 for the quote atom and 1 for truth. These atom IDs and primitive
indices are independent of object handles. Allocate nodes child-first.
Relocation changes pointers while preserving [reference labels](../../../Calculi/Forsp/Reference.lean).
Retain the full binding history for shadowing and environment inspection.
Use the data lane for stack handles and return slots `2j` and `2j+1`
for saved code and environment. Popping reuses those slots. The node
arena grows monotonically until reset. Client handles expire on reset.

## Execution and proof boundaries

Use a resumable phase for dictionary search. A bounded Wasm run counts
internal ticks. An unlimited drive can encounter a logical bound, a
refused allocation or a nonreturning provider. It has no instruction
budget. Compare completed segments to guest transitions and retain
partial phases across calls. Require a resource witness for the converse
simulation of a guest path. Reserve space for all results before calling
a provider. A trap retains preceding effects and locks a Component
instance. Type checking a provider does not prove isolation or progress.

The [text examples](../../../Calculi/ForspSyntax/Examples.lean) include
lexical capture and the [article](https://xorvoid.com/forsp.html)
factorial. Its [source theorem](../../../Calculi/ForspSyntax/Thms.lean)
gives output 120 after 607 guest transitions. A byte-level test must
separately exercise loading, execution and output inspection.

## Check the layout

```sh
make check CHECK_TARGETS=+Silmaril.Wasm.Execution.ForspEngine.Thms
lake env leanchecker --fresh Silmaril.Wasm.Execution.ForspEngine.Thms
```
