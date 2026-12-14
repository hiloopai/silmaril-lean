# Calls

Import [Thms](Thms.lean) for the bridge or [Defs](Defs.lean) for the opt-in
IRSB runner. Existing SQLite runners and their checked terminal RET remain
unchanged. No new imports are required by those runners.

## Contract

Initialize guest.rip to the entry and expected to a singleton external return
address. Supply the architectural linkage separately. An empty expected list
means execution already finished, even with zero fuel. Each active step spends
one block of fuel and requires a unique block at RIP. Faults expose only the
first diagnostic. Unvisited blocks are unchecked.

Block wraps the original Vex.Raw.Block. Only Ijk_Call requires a continuation.
This is supplied metadata, never inferred from instruction length. The body
executes in order with fresh temporaries. Next is evaluated in the resulting
frame, including any memory reads. Snapshot an indirect target before changing
its source if the instruction requires that ordering. All transfers set RIP.
Call pushes the supplied address on the validator list. Return checks the
computed target against the head and pops it. Neither hint writes linkage,
adjusts RSP, restores registers or supplies a missing target. AbiHint is ignored
including its operands. Conditional exits are unsupported. Guest values should
be initialized as unsigned words. Memory retains Codec.Layout bounds and event
tags. Full-width little-endian loads are supported into declared temporaries.

## Correspondence and limits

[PCode](PCode.lean) uses normalized eight-byte operands with VEX guest offsets
and SSA unique indices. CALL and CALLIND carry validator metadata alongside
the target. Data operations use a shared lowering and checked evaluator.
The two terminal dispatchers share transfer validation. encode and decode
are inverse on Code Terminal and Code Next. expand emits actual wrapped IRSBs.
The step and execute equalities cover all inputs, fuel, complete successful
states (including memory events and pending continuations), and errors.

Reverse translation requires the normalized representation. There is no
arbitrary IRSB recognizer, SLEIGH importer, independent ISA semantics, ABI
verification, or proof that supplied continuations equal machine fallthrough.
The stack discipline excludes nonlocal returns. The bounded memory example
uses two adjacent codec regions as linkage slots and R9 for the external
return. It is synthetic.

## Replay

From the repository root with the pinned lean-toolchain binaries on PATH,
the complete closure needs only Lean's standard distribution. In Bash run

```bash
set -eu
export LEAN_PATH=$(mktemp -d)
d=Silmaril/Machine/Ghidra/Varint/VexGhidra
p=Silmaril/Proofs/Machine/Ghidra/Varint/VexGhidra/Calls
for f in ${d%/*}/Codec/{Memory,PCode} "$d/Vex" "$d"/Calls/{Defs,PCode} \
         "$p/Bridge" "$d/Calls/Thms" "$p/Checks"; do
  mkdir -p "$LEAN_PATH/$(dirname "$f")"
  lean -DwarningAsError=true -o "$LEAN_PATH/$f.olean" "$f.lean"
done
leanchecker --fresh Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.Calls.Checks
```

Checks prints axiom dependencies for all public theorems and regressions.
