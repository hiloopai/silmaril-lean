# SQLite varints against Silmaril x86-64

The reference for [length](../../../Silmaril/Machine/X86/SqliteVarint/Thms.lean)
and [short put/get](../../../Silmaril/Machine/X86/SqliteVarint/Short/Thms.lean)
is Silmaril's native byte interpreter. Kernel proofs compare its projected
results with SLEIGH p-code, LibVEX, both translations and both round trips.
They preserve and reflect behavior inclusion for finite programs of admitted
calls. An optional proof covers the shared CFG and the generated Sail targets.
The separate Sail x86 regression supplies no premise to these proofs.

## Replay

Use the root [Lean toolchain](../../../lean-toolchain) and [Lake pins](../../../lake-manifest.json)
with Bash and GNU `sha256sum`. The replay works from a shallow checkout or
source export; it does not need the historical Git object.

```sh
tools/ghidra-varint/native-x86/check.sh
```

Before building, the script checks the 23 distinct paths in
[`INPUTS.sha256`](INPUTS.sha256). The digests are of the raw repository blobs at
[the original reference commit](https://github.com/hiloopai/silmaril-lean/commit/85ac37aaa59ccd5930995fd8292e90c2c942f30b),
covering the full images, lifts and native sources listed by the original check.
These are exact file bytes, including whitespace in `.hex` files. An incomplete
or malformed manifest or any missing or changed input stops replay before Lake.
The script then builds only the theorem target and its dependencies with warnings
fatal, checks the
imports and transitive axioms, replays with `leanchecker --fresh`, then
runs [Check.lean](Check.lean). Fresh replay includes the existing VEX bridge
proofs and can use about 20 GiB of RAM. No external lifter is needed to replay.
For independent regeneration see the [length](../README.md),
[codec](../codec/README.md) and [VEX](../vex-ghidra/README.md) instructions.
The [Sail regression](../vex-ghidra/check.sh) remains a separate command.

For the generated targets, run the following in addition to the core check.
It needs Bash, Python 3, GNU coreutils, Git, curl and internet access on
Linux x86-64 or AArch64.

```sh
tools/ghidra-varint/native-x86/generated.sh
```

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

### Short codec proof

The [codec ABI](../../../Silmaril/Machine/Ghidra/Varint/Codec/Defs.lean)
uses RIP 192 for put and 272 for get. RDI is 16. RSI holds the input word or
result pointer 32. The slot at RSP 72 contains 4096. Unused registers start
at zero and flags start undefined. JBE uses the comparison flags and JNS
uses the sign flag from TEST. The native RET must reach 4096 with RSP 80.

The [caller contract](../../../Silmaril/Machine/X86/SqliteVarint/Short/Defs.lean)
uses the same base zero, extent of at least 80 bytes, slot and input conditions
as the [Sail codec ABI](../../../Silmaril/Machine/Ghidra/Varint/CodecOracle/Defs.lean).
Native read permission covers addresses 0–79. Only 16–17 and 32–39 are
writable. This suffices for the short paths and protects both return slots.
Permission alone never initializes a byte. Any extra caller suffix is
represented in the byte map, outside the accessible window. Put needs no
initialized buffer or result. Get requires the first byte and, when its high
bit is set, a second byte below 128. A one-byte get leaves byte 17 alone.
Arbitrary existing events are allowed.

The kernel binds [all 784 bytes](../../../Silmaril/Machine/X86/SqliteVarint/Short/Image.lean).
At each of the [34 reached PCs](../../../Silmaril/Proofs/Machine/X86/SqliteVarint/Decode.lean)
it reduces the decoder on this image. The
[put](../../../Silmaril/Proofs/Machine/X86/SqliteVarint/Put.lean) and
[get](../../../Silmaril/Proofs/Machine/X86/SqliteVarint/Get.lean) proofs
compose actual executor steps, including flags, sign and zero extension,
the two-digit mask and the return. They fit a 16-instruction budget.

| Calls | Inputs | Ordered data effects, excluding the checked pop |
| --- | ---: | --- |
| Put | 16,384 | Store at 16, or store at 17 then 16 |
| One-byte get | 128 | Load at 16, store eight bytes at 32 |
| Two-byte get | 16,384 | Load at 16 then 17, store eight bytes at 32 |

For two digits `a b`, get stores `(a − 128) × 128 + b` in little-endian
order, including all high zero bytes. All 128 overlong pairs beginning with
hex 80 consume two bytes. `overlong` proves the exact tape and eight output
bytes for `80 00`.

The [memory](../../../Silmaril/Proofs/Machine/X86/SqliteVarint/Memory.lean)
and [call proofs](../../../Silmaril/Proofs/Machine/X86/SqliteVarint/Calls.lean)
establish the following.

- `representable` constructs native RAM from every caller of the stated
  base and size. `Represents` equates each physical byte or hole with its
  caller cell, including the suffix.
- `execution` constructs a successful run from **any** such RAM satisfying
  `Ready`. `Reports` identifies the physical post-memory, unsigned EAX for
  put or AL for get, and the full [caller state](../../../Silmaril/Machine/Ghidra/Varint/Codec/Memory.lean).
  Each `MemEvent.extAccesses` descriptor is annotated from pre-load or
  post-store memory. The proof accounts for every descriptor in order,
  including the final eight-byte pop. The caller log appends just the data
  accesses with kind, region, address, width and payload. Even same-value
  writes are events.
- `reports_unique` rules out spurious projections. `call_spec` and
  `call_iff` use the [short p-code theorems](../../../Silmaril/Machine/Ghidra/Varint/Short/Thms.lean)
  to equate the native observations with the checked p-code relation.

Separately, the driver sweeps the 32,896 inputs above on an 80-byte seed
with holes, a canary and a prior event. It compares raw codec and VEX
invocations with the native return, memory and events. It checks rejection
of missing input and read-only output, and retention of same-value stores.

### Composition and monotonicity

The [existing order](../../../Silmaril/Machine/Ghidra/Varint/Monotonicity/Defs.lean)
`RefinesOn d A B` means that at each initial caller and layout in `d`,
every outcome of `A` is an outcome of `B`. Success contains the ordered
list of return values and the complete final caller. Programs have skip,
calls, sequence and external choice.

`Scoped` requires both branches and every continuation reached after a
successful specification prefix to satisfy the entry conditions.
Single calls need only their own link. For arbitrary mixtures, `common`
requires both links (length uses RSP 8 and link 0x1234) and a short get
input. `common_inhabited` supplies a caller with holes and `80 00`.
`closed` admits every program with short puts there and preserves the
domain. `roundtrip` also covers put followed by get from a fresh buffer.

In the [composition proof](../../../Silmaril/Proofs/Machine/X86/SqliteVarint/Programs.lean),
`threaded` replays each outcome with the very same physical post-memory
at the next entry. Registers are reinitialized for each external call.
`completed` gives a witness and `frame` retains the extent, event prefix
and all cells outside the writable ranges, including their initialization.

`admitted` **proves** both p-code admission and the successful-specification
premise required by the [VEX bridge](../../../Silmaril/Machine/Ghidra/Varint/VexGhidra/Thms.lean).
`pcode_equivalent` covers the compiled p-code program, whose codec calls
validate the entire lift and exclude exhausted fuel. `bridge_equivalent`
proves the [conversions](../../../Silmaril/Proofs/Machine/X86/SqliteVarint/Bridge.lean)
succeed and identifies five equivalent [successful-outcome machines](../../../Silmaril/Machine/Ghidra/Varint/VexGhidra/Defs.lean).
The raw VEX budgets are 12 and 4 blocks. Whole-program conversion checks
are separate from running VEX blocks or converted p-code packets.

For any of these targets, `order` proves on the same scoped domain

```
RefinesOn d (runs native p) (runs native q) ↔ RefinesOn d (target p) (target q)
```

`common_order` needs only supported programs. `strict_choice` shows strict
inclusion when a length/put/get sequence with input 128 gains a branch
with input 129. The counts coincide, but the result stores differ.
Outside admission, p-code can report specific faults, the native runner
can return `none`, and the VEX relations retain only successes. No claim
compares those failures or partial effects.

### Generated targets

[generated.sh](generated.sh) regenerates both p-code targets with the
[pinned Sail compiler](../backends/sail/toolchain.sh) and
[Lean support](https://github.com/rems-project/lean-sail/tree/e4745c82fe329f162700020dcd31da6b342473b9).
It verifies the SHA-256 of each Sail source and emitted Lean model before
compiling. The emitters and support checkout remain untouched.
[Module staging](stage-modules.py) copies the sources to a separate tree,
adds `module`, public imports and exposed public visibility for reduction
across imports, and adds `meta` annotations only for the `match_bv`
elaborator and the necessary elaboration imports. A reverse check recovers
every input byte after removing those annotations, including each emitted
model's definitions. The [length](../backends/sail/Check.lean.in) and
[codec](../short-sail/Calls.lean.in) target proofs are staged as modules too,
reusing only the codec input constructors from the oracle ABI. No x86
tables or oracle theorems enter the proof. [NativeTargets](Generated.lean.in)
checks module metadata for the staged imports, audits axioms and the
reference boundary, and is independently replayed with `leanchecker --fresh`.

`graph_equivalent` covers the shared CFG. `generated_equivalent` and
`generated_order` use the actual emitted dispatchers. Length observes EAX
and carries the caller through a register-only target. For codec,
`codec_output` proves success at every sufficient budget and uniqueness
of **every** successful count and output memory, even before requiring
an [encoded caller](../short-sail/Packing.lean.in). This is a theorem
about these Lean outputs. The compiler and emitters are outside the proof.

VeIR has separate [length](../backends/veir/Length/README.md) and
[codec](../short-veir/README.md) checks. The length theorem requires
inspection of the emitted function. The [short target proof](../short-veir/ShortVeir/Replies.lean)
requires structural acceptance and a representing memory. Its standalone
program comparison uses the prior oracle. The pinned VeIR compiler is
4.35.0-rc4. Under the root nightly, upstream deprecations and an unused
binder fail the warning-fatal build. There is no joint native/VeIR order
theorem here.
