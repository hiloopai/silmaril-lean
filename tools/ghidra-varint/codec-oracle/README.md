# Independent Sail x86 execution of the short SQLite codec

The [public model](https://github.com/rems-project/sail-x86-from-acl2/tree/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model)
fetches [codec.hex](../codec/codec.hex) from RIP 192 (put) or 272 (get).
SHA-256 of the 784 decoded bytes is
`160d859e26b32a4ae9ccad2024703abcbcb25391b0a8a1f2ba99cc16c58fed81`.
The [pinned build](https://github.com/hiloopai/silmaril-lean/tree/4bdb186908d2bbca526f429e9b798ff166cca0b0/tools/ghidra-varint/oracle)
identifies the model, Sail compiler and generated C and adapts the final
byte lookup to retain the original fetch or data tag.

## Concrete checkpoint

On Linux x86-64 with Git, curl, tar, GCC, GMP, zlib development headers
and Python 3, use a new external directory.

```sh
tools/ghidra-varint/codec-oracle/build.sh /tmp/codec-x86
tools/ghidra-varint/codec-oracle/replay.sh /tmp/codec-x86
```

The [adapter](run.c) separates the immutable instruction image from
ordinary mutable RAM. Both kinds of data access use the same RAM.
Addresses overlap numerically with the image. The low canonical
addresses are in an abstract application view. RDI is 16. RSI is the
word or result address 32. Entry RSP is 72, congruent to 8 modulo 16.
The disjoint stack slot holds the little-endian return PC 4096.
Execution stops after retiring C3 and checking RIP and RSP (80).

[Tests](test.py) check ordered byte accesses, all eight pop reads and
the whole final RAM. Public put takes 5 or 12 instructions. On two bytes
the branch at 205 goes to 216. The tail jump at 207 to helper entry 0
is outside this domain. Get takes 8 or 16 instructions, including
overlong pairs. The short paths leave the scratch area untouched.
Missing data or linkage and insufficient fuel are adapter rejections.
These tests and artifact hashes alone give no ISA soundness theorem.

## Relative theorem

The [theorem header](../../../Silmaril/Machine/Ghidra/Varint/CodecOracle/Thms.lean)
compares the actual checked p-code with the independent
[projected oracle](../../../Silmaril/Machine/Ghidra/Varint/CodecOracle/Defs.lean).
The kernel boundary on the oracle side is the reified specialization
of the Sail x86 dispatcher. The Sail compiler and interpretation of its
generated C into raw oracle rows remain outside the kernel. The
[compression certificate](certificate.py) checks the compact snapshot
against the full raw columns by kernel conversion. Neither a digest
nor a successful test run supplies a semantic premise.

After the external build, install pycparser 3.0 for Python 3.10+ and
use the repository's pinned Lean version.

```sh
tools/ghidra-varint/codec-oracle/extract.sh /tmp/codec-x86
cd tools/ghidra-varint
lake build --wfail +Silmaril.Machine.Ghidra.Varint.CodecOracle.Thms
lake env leanchecker --fresh Silmaril.Machine.Ghidra.Varint.CodecOracle.Thms
```

## Coverage

The new names live in `Silmaril.Machine.Ghidra.Varint.CodecOracle`.
The [snapshot][snapshot] includes the entire image and four paths.
Only 34 distinct instruction starts and 111 distinct instruction-byte
positions are reached. An untaken JBE at 196 fetches just its opcode.
An untaken JNS at 286 fetches its two opcode bytes. Fetch length can
therefore differ from the instruction span. The oracle supplies the checked successor.
The window guard covers even the skipped displacement.

| Entry and input | Lanes | Instructions | Fetched bytes | Ordinary accesses before RET |
| --- | ---: | ---: | ---: | --- |
| Put 0 through 127 | 128 | 5 | 15 | Write 16 |
| Put 128 through 16383 | 16256 | 12 | 39 | Write 17, then 16 |
| Get first byte below 128 | 128 | 8 | 26 | Read 16, write 32 through 39 |
| Get first byte at least 128, second below 128 | 16384 | 16 | 52 | Read 16, read 17, write 32 through 39 |

The two-byte get lane is `(a − 128) * 128 + b`. Both digits vary
independently. All 128 overlong pairs beginning with 80 hex are included.
The unused second byte on a one-byte get can have any value or be
uninitialized. The put argument ranges over the entire short domain.
The source and target use the same caller bytes, layout and event prefix.

**Entry profile.** Application view, 64-bit mode, clear exception,
machine-status and fault indicators, EFER.LMA and CS.L set, CR0 and
visible CS and DS selectors zero, hidden DS attributes zero. RAX, RCX,
RDX and initial flags are zero. The adapter supplies the argument,
RIP and RSP values above. The extractor admits writes only to RIP, RSP,
RDI, RSI, RAX, RCX, RDX and flags and checks the profile after each step.
Unhandled register reads fail extraction. This does not quantify over
arbitrary initial registers or prove correctness of an ABI wrapper.

**Memory.** `Backing` requires base zero, at least 80 backing cells and
initialized slot bytes 72 through 79 encoding 4096. `abi` checks the
canonical low addresses, alignment and disjointness. The red-zone scratch
reservation is [62, 72). Other than the pop and initialized input bytes
on get, the initial contents, initialization bits, array tail and event
prefix are unrestricted. The RAM adapter treats a missing byte as a
read rejection and initializes a byte on write. Every ordinary read and
write uses that mutable RAM. Instruction fetch has a separate immutable
image. This is a Harvard application-level profile without paging,
self-modification, or a claim that the low addresses are mapped by an OS.

**Byte identity.** [Image][image] independently includes the fixture text.
`parsed_fixture` decodes it in Lean and proves that the resulting list
is exactly `snapshotBytes` from oracle extraction. `image` comes from
that text. `invokeOn code` accepts externally supplied bytes.
`retire` requires equality of **all 784 bytes** with the independent
snapshot, including unexecuted code and padding. For each reached row
`rowBytes` also compares two distinct literal fields with slices of
the supplied bytes at the row PC.

* `fetch` records exactly the observed instruction reads, in order.
* `window` holds up to 15 bytes starting at the PC, including lookahead
  and padding. This is an identity guard. It charges no extra fetch.

[Binding][binding] proves `bound_to_rows`, `row_identity` and
`changed_image`. A successful invocation implies whole-image textual
identity and checked rows. For every checked row, both literal lists
equal the corresponding slices of the independent input. Any image
change rejects the invocation, even beyond the windows. These
equalities bind bytes and rows. How those bytes decode and determine
successors and effects remains part of oracle extraction.

**Projection.** `checks` validates the fetched bytes, connected RIP
edges, RSP 72 before the return and terminal C3 with RIP 4096 and RSP 80.
`groups` retains every ordinary byte callback grouped by instruction.
`transfer` checks reads against current RAM and updates it from the
actual ordered writes. A word event requires eight consecutive writes
whose values and order equal the little-endian expansion of the
reassembled word. Single buffer reads and writes each give one event.
The only accesses omitted from public events are the final pop reads.
`linkage` identifies all eight, and `retire` checks them against the
final RAM. The pre-pop footprint theorems exclude any slot or scratch
write. The returned count projects EAX for put and AL for get.
The whole final array and event prefix stay observable.

## Proof route

* [Paths][paths] checks the connected byte fetches and reduces the
  independent table to the exact ordered access groups. [Memory][memory]
  relates each such group to the caller-facing memory operations and
  proves preservation of the return slot.
* [Calls][calls] proves that the selected lane runs to completion.
  `retirement` proves matching checked p-code completion for any
  sufficient fuel (12 for put, 16 for get). `checked_candidate` applies
  to a supplied list passing `Codec.decode`. `checked_images` exposes
  both the independent byte check and the candidate packet check. `call_iff` excludes extra
  completed p-code outcomes at any fuel. The proof uses the
  [concrete short p-code execution theorems][short] and independently
  derives the same arithmetic effects from the oracle rows. The
  codec specification alone supplies no x86 execution facts.
* [Programs][programs] proves `runs_iff`, `completed`, `frame` and
  `order` for [the request language][mono]. Each successful call leaves
  backing, linkage and a short readable input for the next call.
  `put_first` admits an initially uninitialized buffer. `short_order`
  preserves and reflects pointwise complete behavior inclusion for any
  two finite short programs on the common `ready` domain. Composition
  re-enters the ABI profile at each call, carrying the whole caller
  state forward. It makes no claim about a compiled caller restoring
  hidden registers or pushing the next return address.
* [Pair][pair] proves `ready_inhabited`, recovery of every short word
  and all eight result bytes in `roundtrip`, and `strict_pair`. A choice
  between 128 and 129 adds a distinct outcome despite identical counts.

The base p-code model also reports layout, bounds and uninitialized
faults. Those diagnostics have no established ISA counterpart here.
Failed admission, missing linkage or input, exhaustion and absence of an
oracle reply do not certify a source fault. Layout relocation, long
encodings, direct helper entry, length, other images, emitted backends
and divergent or privileged x86 execution are outside this theorem.

## Trust and reproducibility

1. The [oracle build][build] pins the REMS source archive, the
   [Sail 0.20.3 release][sail], its bundled Z3 and the
   [generated source digests][generated]. The adapter changes only the
   final read in [`rb`][prelude] to retain the access kind. Stores go
   through `wb`, `bang_memi` and paired plain platform write callbacks.
   The [model dispatcher][step] performs fetch, decode and execution.
2. [derive.py](derive.py) imports the pinned [C evaluator][evaluator]
   and [profile][profile] outside the checkout. It extends the primitive
   interface and register whitelist locally. Primitive applications over
   columns evaluate pointwise. A nonuniform Boolean splits the input
   domain and restarts the specialization of each part. The collector
   requires disjoint, exhaustive lanes and identical control, addresses
   and count within each path. It retains **460800 byte values** across
   32896 lanes, including the actual linkage reads. Population count is
   evaluated on the whole byte domain. Undefined flag bits remain
   symbolic and cannot select a control branch or observable byte.
   The diagnostic projection below applies. No p-code is read.
3. The **oracle-side trusted boundary** is the fidelity of the Sail
   model, its translation to the identified C, the restricted Python
   interpretation of that C and runtime primitives, the profile and
   memory adapters, lane enumeration and reification of raw rows as
   data. Lean does not prove that parsing or evaluating the Sail or C
   sources produces those rows. GCC execution is a separate regression
   check. Neither archive provenance nor agreement with the C driver
   closes this boundary.
4. The compact field search is untrusted. [certificate.py](certificate.py)
   reads the raw columns independently and reifies literal 128-byte
   blocks, sharing identical data. Five closed Lean equalities compare
   the decoded image and [`tabulate`][table] of each path to those data,
   including both literal byte slices, successor, stack pointer, return bit,
   callback address, direction, value and ABI count. All five must be
   axiom-free. A one-lane shift must fail kernel conversion. The source
   digest and byte-for-byte regeneration check identify artifacts only.
5. No candidate lifter, translator, optimizer or solver is trusted to
   establish refinement. Lean interprets the exact admitted packets.
   The kernel proofs are relative to the independently extracted oracle
   table and the stated entry and observation boundary. They do not
   prove a general ISA, decoder, compiler or hardware soundness result.

### Logging and flags

Upstream [`memi`][prelude] calls [`log_memory_read`][logging]
unconditionally after the platform read. The pinned `rb` tag adapter
calls `oracle_read` directly and bypasses that print for both fetch and
data reads. The C build retains `bang_memi` write printing. The Python
evaluator suppresses that print, and the concrete comparison ignores
diagnostic lines. The two log functions read RIP and format output.
[`observe_mem_write`][accessors] returns unit. The replay records the
tagged accesses and paired writes at the memory boundary itself.

The profile is single-threaded with no concurrent agents, callbacks
from logging, device I/O or dependence on output, timing or the log
sink. Diagnostic output is assumed to complete without failure or
state effects. Nothing consumes a diagnostic action to choose a later
memory reply, instruction or branch. Omitting this output is a stated
projection and source-side assumption. Lean does not prove trace
independence for arbitrary callback environments. The public trace
contains ordered data events, with the checked return-slot reads
accounted for separately. **No flag agreement, including OF, is
claimed.**

### Downstream interface

`derive.py` imports `specialize.Model` and `extract.PROFILE` at
[4bdb186908d2bbca526f429e9b798ff166cca0b0][evaluator]. The model pin
is [0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf][step]. Run the extractor
in its own process because it extends the register and primitive
interface in memory. `collect(model, image, kind, domain)` returns
the ordered row metadata, ABI count and uncompressed columns, in
domain order. Each row has PC, fetch, window, next PC, post-RSP, RET
bit and ordered (kind, address) pairs. The field search consumes
these data separately.

Import `Silmaril.Machine.Ghidra.Varint.CodecOracle.Thms` for the Lean
bridge. Use `checked_images` with `hexBytes hexText.toList = some code`,
successful candidate decoding, a lowered descriptor, `Backing` and
`Input`. Its conclusion gives source execution on the supplied code
and checked target equality at all sufficient budgets. For compositions
use `runs_iff` or `short_order`. No length theorem or evolving
length snapshot is imported.

### Local replay

The [library check](check.sh) needs only the repository toolchain, Bash
and coreutils. It verifies the codec manifest, builds with warnings
fatal, re-elaborates the included fixture even with a warm Lake cache,
prints axiom dependencies, enforces the repository allowlist and
replays [the controls][checks] and all imports via `leanchecker --fresh`.
Run both this and the external extraction for a full relative replay.

```sh
tools/ghidra-varint/codec-oracle/check.sh
```

The opcode at 223 (C1 → C0) and immediate at 225 (7 → 8) are changed
one at a time in the input only. All oracle rows and metadata stay
fixed. The kernel proves rejection by the individual shift row, the
path and the invocation. The concrete immediate edit changes
put(128) from 81 00 to 80 00 hex with identical PCs and count.
Kernel controls also cover a skipped displacement at 197, padding at
241 and the distant byte 783. The last edit passes all local put
windows and fails the whole-image check. Other controls include a
changed taken displacement, deleted RET,
incomplete slot, stack write, reversed word, unreadable or long input,
missing candidate packet and successful overlong get. The external
check compares the C driver's ordered callbacks and fetch counts against
the uncompressed oracle rows on the 13 concrete cases.

[snapshot]: ../../../Silmaril/Machine/Ghidra/Varint/CodecOracle/Snapshot.lean
[table]: ../../../Silmaril/Machine/Ghidra/Varint/CodecOracle/Table.lean
[checks]: ../../../Silmaril/Machine/Ghidra/Varint/CodecOracle/Checks.lean
[paths]: ../../../Silmaril/Proofs/Machine/Ghidra/Varint/CodecOracle/Paths.lean
[memory]: ../../../Silmaril/Proofs/Machine/Ghidra/Varint/CodecOracle/Memory.lean
[calls]: ../../../Silmaril/Proofs/Machine/Ghidra/Varint/CodecOracle/Calls.lean
[programs]: ../../../Silmaril/Proofs/Machine/Ghidra/Varint/CodecOracle/Programs.lean
[pair]: ../../../Silmaril/Proofs/Machine/Ghidra/Varint/CodecOracle/Pair.lean
[short]: https://github.com/hiloopai/silmaril-lean/blob/4262be912ce4c6f6bc2f304336d1e064a61127b7/Silmaril/Machine/Ghidra/Varint/Short/Thms.lean
[mono]: https://github.com/hiloopai/silmaril-lean/blob/443583aec493c4b007de05c3883194e8f66fc667/tools/ghidra-varint/monotonicity/README.md
[build]: https://github.com/hiloopai/silmaril-lean/blob/4bdb186908d2bbca526f429e9b798ff166cca0b0/tools/ghidra-varint/oracle/build.sh
[generated]: https://github.com/hiloopai/silmaril-lean/blob/4bdb186908d2bbca526f429e9b798ff166cca0b0/tools/ghidra-varint/oracle/generated.sha256
[evaluator]: https://github.com/hiloopai/silmaril-lean/blob/4bdb186908d2bbca526f429e9b798ff166cca0b0/tools/ghidra-varint/oracle/specialize.py
[profile]: https://github.com/hiloopai/silmaril-lean/blob/4bdb186908d2bbca526f429e9b798ff166cca0b0/tools/ghidra-varint/oracle/extract.py
[sail]: https://github.com/rems-project/sail/releases/tag/0.20.3-binary
[prelude]: https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/prelude.sail
[step]: https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/step.sail

[image]: ../../../Silmaril/Machine/Ghidra/Varint/CodecOracle/Image.lean
[binding]: ../../../Silmaril/Proofs/Machine/Ghidra/Varint/CodecOracle/Binding.lean
[logging]: https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/logging.sail#L57-L63
[accessors]: https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/memory_accessors.sail#L111
