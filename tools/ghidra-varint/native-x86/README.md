# SQLite varints against Silmaril x86-64

[Length agreement](../../../Silmaril/Machine/X86/SqliteVarint/Thms.lean)
is a kernel theorem for every unsigned 64-bit input. The short codec comparison
is an executable sweep over all input values on a particular caller. Both
compare the native byte interpreter with the original SLEIGH p-code and LibVEX
lifts. Neither uses a Sail certificate.

## Replay

From a checkout containing the [reference commit](https://github.com/hiloopai/silmaril-lean/commit/85ac37aaa59ccd5930995fd8292e90c2c942f30b),
use the root [Lean toolchain](../../../lean-toolchain) and [Lake pins](../../../lake-manifest.json).

```sh
tools/ghidra-varint/native-x86/check.sh
```

The script compares the images, lifts and native sources to that commit, builds
only the theorem target and its dependencies with warnings fatal, checks the
imports and transitive axioms, replays with `leanchecker --fresh`, then
runs [Check.lean](Check.lean). Fresh replay includes the existing VEX bridge
proofs and can use about 20 GiB of RAM. No external lifter is needed to replay.
For independent regeneration see the [length](../README.md),
[codec](../codec/README.md) and [VEX](../vex-ghidra/README.md) instructions.
The [Sail regression](../vex-ghidra/check.sh) remains a separate command.

## Reference and trust

The [model guide](../../../docs/x86.md) describes a handwritten sequential,
64-bit user-mode model following the Intel SDM. The public history records
[Karan Brar and coauthors, #5](https://github.com/hiloopai/silmaril-lean/commit/a6c827c0171acf1c284e604870933501079bcdd2)
for the core, `Ext` and `Ext8`, and
[Jad-Elkhaleq Ghalayini](https://github.com/hiloopai/silmaril-lean/commit/cc0a02706acc8ffc69e3d1593e954c01ca3f8846)
for the memory events. The public commit history does not establish sole
authorship. The core predates the [length lift](https://github.com/hiloopai/silmaril-lean/commit/44e7e5ec378e4a845aa20b23c512ce03d4ea36d9).
Its decoder and executor do not consult the IRs or the expected answers.
There is no hardware, Sail or ACL2 correspondence assumption or theorem here.

The [Harvard adapter](../../../Silmaril/Machine/X86/SqliteVarint/Defs.lean)
takes up to 15 immutable image bytes at RIP, calls
[`Ext.decode`](../../../Silmaril/X86/Ext/Encoding.lean), then
[`Ext.exec`](../../../Silmaril/X86/Ext/Semantics.lean) with the decoded length
and separate [permission-checked RAM](../../../Silmaril/Process/Memory.lean).
This replaces the unified fetch of [`Ext.step`](../../../Silmaril/X86/Ext/Machine.lean).
Code and data can share numeric addresses. A data write cannot change the next
fetch. Self-modification, OS mappings, faults on fetching the caller's next
instruction, interrupts and other execution modes are outside the claim.

Only a successful RET [pop](../../../Silmaril/X86/Stack.lean) to the designated
link finishes a run. A different target, exhausted fuel, failed decode, trap,
undefined condition or failed access gives no result. The raw
[p-code](../../../Silmaril/Machine/Ghidra/Varint/PCode.lean),
[codec](../../../Silmaril/Machine/Ghidra/Varint/Codec/Run.lean) and
[VEX](../../../Silmaril/Machine/Ghidra/Varint/VexGhidra/Vex.lean) interpreters
recognize their RET sequences and abstract away the pop. Agreement excludes
RSP, RIP, other registers, flags, fault behavior and instruction traces.
The native PC lists are diagnostics. VEX marks are checked for coverage only.

## Coverage and results

The SQLite 3.50.4 excerpts were compiled for x86-64 with GCC 14.2.0 and
`-O2 -DNDEBUG`. Compilation and lifting are external to the theorem.
Digests below are SHA-256 of decoded bytes. The comparison uses SLEIGH
`x86:LE:64:default` and PyVEX `ArchAMD64()`.

| Image | Bytes | Raw p-code spans | Distinct raw VEX marks | SHA-256 |
| --- | ---: | ---: | ---: | --- |
| [Length](../length.hex) | 33 | 10 | 9 | `dfc3f00883926a730c471575e548128850d6ca6c0d41d5c749a6f7296262ae1d` |
| [Codec](../codec/codec.hex) | 784 | 194 | 35 | `160d859e26b32a4ae9ccad2024703abcbcb25391b0a8a1f2ba99cc16c58fed81` |

`Ext` matches all span lengths except codec offset 59, `80 64 24 f6 7f`
(`and byte [rsp-10], 127`). [`Ext8.decode`](../../../Silmaril/X86/Ext8/Basic.lean)
covers this helper instruction. All executed paths use `Ext` exclusively.
Length skips the padding at 26. Short codec paths visit 34 distinct instructions
(111 bytes), excluding the VEX entry at 207 that jumps to the helper.
Long puts, direct helper execution and gets of three or more bytes are untested.

### Length proof

At RIP 0, RDI holds the argument and RSP is 8. The only memory condition is
a readable little-endian eight-byte link there. `stack_linked` gives a witness.
Other initial registers and flags are arbitrary. The theorem allows any link
word, including the low canonical links of the [existing ABI](../oracle/TRUST.md).
The native run reaches the link with RSP 16, unchanged RAM and exactly one
[access descriptor](../../../Silmaril/X86/MemEvent/Defs.lean), the pop.
The common observation is unsigned EAX and unchanged caller memory.

The [proof](../../../Silmaril/Proofs/Machine/X86/SqliteVarint/Length.lean)
reduces the decoder at each reached PC. SHR divides RDI by 128 and defines
ZF for JE/JNE. MOV preserves it. Each loop at 16 increments EAX without
overflow and removes another seven bits. At most nine iterations fit the
32-instruction budget. The two raw results follow from
[`length_checked_all_six_agree`](../../../Silmaril/Machine/Ghidra/Varint/VexGhidra/Thms.lean).
The [group count](../../../Silmaril/Machine/Ghidra/Varint/Thms.lean) is 1 for
zero and 10 when bit 63 is set. SQLite's wire format uses at most nine bytes.

The driver tests 0, 1, the maximum word and both neighbors of every threshold
from 2⁷ through 2⁶³, including each threshold. Changing only the first
shift to 6 separates native from both lifts at 64 (2 versus 1).
[Undefined flags](../../../Silmaril/X86/Ext/Flags.lean) stay absent.
SHR by 7 leaves AF and OF undefined. The
[p-code shift](../../../Silmaril/Machine/Ghidra/Varint/Fixture.lean) instead
retains the incoming OF (tested at 64 with both values). VEX uses lazy
condition-code operands. Substituting JO for the native JE fails, as do
unsupported bytes, truncation, too little fuel and missing or incorrect linkage.

### Short codec runs

The [codec ABI](../../../Silmaril/Machine/Ghidra/Varint/Codec/Defs.lean)
uses RIP 192 for put and 272 for get. RDI is 16. RSI holds the input word or
result pointer 32. The slot at RSP 72 contains 4096. Unused registers start
at zero and flags start undefined. JBE uses the comparison flags and JNS
uses the sign flag from TEST. The native RET must reach 4096 with RSP 80.

| Calls | Inputs | Ordered data effects, excluding the checked pop |
| --- | ---: | --- |
| Put | 16,384 | Store at 16, or store at 17 then 16 |
| One-byte get | 128 | Load at 16, store eight bytes at 32 |
| Two-byte get | 16,384 | Load at 16 then 17, store eight bytes at 32 |

All 128 overlong pairs are included. `80 00` returns 2 and stores zero.
The comparison checks unsigned EAX for put or AL for get and the entire
[caller state](../../../Silmaril/Machine/Ghidra/Varint/Codec/Memory.lean).
The 80-byte seed has holes, a canary and an event prefix. The adapter uses
`MemEvent.extAccesses` with pre-load and post-store values, retaining order,
kind, region, address, size and payload even for same-value stores. Missing
input bytes and writes to read-only RAM fail. This sweep does not prove
the projection, agreement for arbitrary callers, or multi-call refinement.
