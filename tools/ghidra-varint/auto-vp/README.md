# Execute Lean-generated VEX translations in Ghidra

Use the root lean-toolchain, Python 3.10+ (tested on 3.13), JPype1 1.6.0,
JDK 21 and the extracted [Ghidra 12.0 release](https://github.com/NationalSecurityAgency/ghidra/releases/tag/Ghidra_12.0_build).
The ZIP SHA-256 is
`af43e8cfb2fa4490cf6020c3a2bde25c159d83f45236a0542688a024e8fc1941`.
From the repository root, with a Python virtual environment active, run

```sh
pip install JPype1==1.6.0
export GHIDRA_HOME=/path/to/ghidra_12.0_PUBLIC
export LEAN_PATH=$(mktemp -d)
d=tools/ghidra-varint/auto-vp
sh "$d/build.sh" "$LEAN_PATH"
python "$d/run.py" "$d/example.json" /tmp/program.json
python "$d/test.py"
```

[example.json](example.json) is a complete request. Replace blocks with any
list of [Vex.Raw.Block](../../../Silmaril/Machine/Ghidra/Varint/VexGhidra/Vex.lean)
values in Lean's derived JSON format. Constructors have a single key whose
value contains the named fields. Nullary constructors are strings. Include
all structure fields, even defaults. Bytes are null or 0–255. Guest slots
must be unsigned 64-bit words. This restriction excludes out-of-range initial
Nat values admitted by the formal Guest structure. Program literals and
diagnostic payloads have no such restriction. The CLI rejects duplicate keys,
nonintegral numbers, unknown fields and malformed constructors. Input is data.
Use resource limits for untrusted files, especially fuel, nesting and number
sizes. Ordinary Python, Lean and JVM resource and parser limits apply.

[AutoVPIO.translate](../../../Silmaril/Machine/Ghidra/Varint/VexGhidra/AutoVPIO/Defs.lean)
serializes AutoVP.PCode.program and runs Vex.execute and AutoVP.PCode.execute.
The CLI writes output only after Ghidra agrees with both on the first fault
or the entire guest and caller state, including ordered events. This is a
per-run differential check. The [allocator proof obligation](../../../Silmaril/Machine/Ghidra/Varint/VexGhidra/AutoVP/Step.lean)
remains open and this external adapter is unproved.

## Raw p-code and host contract

Output contains program, context and result. Each block has address, ops and
faults. Operations are [mnemonic, output or null, inputs]. Varnodes are
[space, unsigned offset, byte size]. From Python with this directory on the
import path, engine.materialize(block) returns a Java list of actual PcodeOp
objects. engine.execute(program, context) replays trusted output without Lean
or VEX syntax. Keep mode fixed because the Lean allocator specializes it.
Only the source CLI accepts untrusted program data.

* The language is x86:LE:64:default. Guest offsets are unrelated to Ghidra's
  architectural register numbering. They occupy persistent unique bytes below
  256. Lean unique offset u becomes 256+2u. Expansion scratch occupies the
  intervening eight-byte slots. Boolean values occupy one byte. LOAD and STORE
  use the language's RAM space ID.
* Ghidra PcodeExecutor executes standard instructions, including relative and
  external branches and RETURN. The host selects the first block at the PC,
  charges one fuel per block, copies a taken external destination into guest
  RIP and stops at RETURN. Block keys retain full natural numbers. Ghidra
  sequence addresses use their low 64 bits. Code is separate from data RAM.
* The adapter expands shift checks and AMD64 lazy conditions into native
  arithmetic and local branches. The only remaining CALLOTHER uses the first
  index after language userops. auto_vp_fault(index, optionalValue) terminates
  with the indexed block-local [diagnostic, optionalField] and fills that
  field from the unsigned operand when present. No partial state escapes.
* RAM accesses are staged through Ghidra's byte state. The host enforces
  [Codec.region](../../../Silmaril/Machine/Ghidra/Varint/Codec/Memory.lean)
  in buffer/result/scratch priority order, checks initialization, and commits
  one event per successful access. Ghidra performs the transfer. For layouts
  admitting a word across the end of Ghidra RAM, the host stages that STORE
  at zero and commits at the original logical address. No layout validity
  check is added. The checked RET suffix uses the model's abstract linkage.
