# SQLite varint verification boundaries

**The #10154 base has no ISA soundness theorem.** See the
[separate revisions](#oracle-and-observation-results-on-separate-revisions)
for oracle-relative length and short-codec results. Local proofs start
at concrete Ghidra p-code. ISA soundness requires independent Sail x86
execution from the *same bytes*, with immutable code and separate mutable
data. Agreement with a SQLite specification, or with Sail and VeIR
programs emitted from p-code, establishes a different property.

- [Oracle assumptions](oracle.md) trace initialization, decode, arithmetic,
  memory, return, failure and undefined values to the pinned REMS sources.
- [Instruction inventory](coverage.md) links every marker to its Sail
  opcode arm, including unreachable padding.
- [Replay instructions](#replay) exercise the pins, negative controls,
  existing axiom checks and kernel replay. This ledger adds no theorem.

## What the claims mean

Fix a code image C, an entry, related initial states and an observation.
Let S, P and T denote sets of observable behaviors of the Sail x86
machine, raw p-code and a translated target, respectively. Use the same
input on each side. Include faults, stuck execution and divergence in the
model of behavior, or rule them out separately on the specified domain.

| Property | Required statement |
|---|---|
| Soundness for transferring a raw safety proof to the ISA | S ⊆ P. Every allowed machine run has a matching raw run. On the success domain require progress, total first return and a nonempty set of outcomes. A partial-correctness implication assuming a successful return can hide a missing decoder or an empty relation. |
| Target refinement | T ⊆ P rules out extra target behaviors. It permits removing source behaviors. For transferring a property of T back to the ISA, also establish S ⊆ T, for example via P ⊆ T. Two subsets of P need not agree. |
| Observational equivalence | Both inclusions on the same domain and projections. For deterministic raw p-code with a proved unique success, showing existence and matching success for **all** Sail runs gives equality at that observation. |
| Input-domain monotonicity | For A ⊆ B, the union of the *same* semantics over A is included in its union over B. A universal theorem on B restricts to A. Extension to B requires proof on new inputs. If the translation itself changes, prove it agrees on the old domain. Enlarging permissions or changing initialization can replace a fault by success. |
| Behavior-set monotonicity | For a fixed relation R from source to target observations, X ⊆ Y implies R[X] ⊆ R[Y]. This set fact alone establishes neither translation correctness nor that a concrete compiler computes R. Restricting choice policies shrinks S and cannot justify a universal claim about the larger S. |
| Fuel stability | Once a deterministic run has returned or reached a genuine first fault at budget k, every larger budget should preserve that result and its completed trace. Exhaustion can disappear. Under prefix observation, larger budgets should extend the completed prefix. Source markers and target blocks require separate cost bounds. |

For the [length runner][lenrun] and [codec runner][run], induction on
completed steps is a route to stability. The zero-fuel case returns
`exhausted`. [Checked invocation][call] checks the packet list and layout
before execution. The existing length bound below is a positive result
for one entry. This ledger makes no general monotonicity claim for the
translators, fault traces, or other domains. In particular, monotonicity of
the *numeric* group count in the input is a separate arithmetic property.

## Public inputs

The base is [#10154 at `d5cb755f`][parent]. Each image starts at offset
zero in its own code space. Offsets below are decimal. SHA-256 is over
decoded bytes, including padding.

| [SQLite 3.50.4][sqlite] excerpt | Image and entry offsets | SHA-256 |
|---|---|---|
| `sqlite3.c` lines 36946–36950 | [Length](../length.hex), 33 bytes, 0 | `dfc3f00883926a730c471575e548128850d6ca6c0d41d5c749a6f7296262ae1d` |
| Lines 36688–36900 | [Codec](../codec/codec.hex), 784 bytes, helper 0, put 192, get 272 | `160d859e26b32a4ae9ccad2024703abcbcb25391b0a8a1f2ba99cc16c58fed81` |

The [length](../build-bytes.sh) and [codec](../codec/build-bytes.sh)
scripts select the excerpts, declarations, compiler flags and sections.
The reference build uses Debian GCC 14.2.0-19, binutils 2.44-3, x86-64,
`-O2 -DNDEBUG` and no control-flow protection. In particular the length
assertion is disabled. The [reproduction guide](../codec/README.md)
pins the amalgamation ZIP and the CPython 3.13 Linux pypcode 3.3.3 wheel.
[Length](../regenerate.py) and [codec](../codec/regenerate.py) select
`x86:LE:64:default`, hash the compiled SLEIGH language and processor
specification, and map register identities, widths, RAM space, control
targets and unique temporaries into Lean syntax. The [length](../SHA256SUMS)
and [codec](../codec/SHA256SUMS) manifests pin C, hex text and Lean fixtures.
These checks establish reproducibility. Semantic preservation by the
compiler, linker, extractor, SLEIGH, renderer and packet interpreter
remains outside those checks. A proof for literal bytes and packets can
avoid trusting lift correctness by proving their correspondence directly.

## Raw observations and the proposed ISA contract

**Length.** [Raw semantics][lenrun] use byte widths, natural numbers for
unsigned values, low-register aliases, ordered flag writes and fresh
temporaries per marker. Match well-sized registers and Boolean flag
values at live reads. A four-byte raw write can preserve upper bits
until explicit zero extension. `BOOL_NEGATE` flips bit zero.
[Invocation][length] starts with RDI = x and observes EAX and an opaque
caller. Both interpreters require the exact load-RIP, add-eight-to-RSP,
return-RIP triple and replace it with completion. They never read or pop
the linkage slot.

The smallest total ISA claim is for this one 33-byte image. For every
UInt64 x and legal [entry and choice policy](oracle.md#entry-progress-and-return),
prove every run retires its first RET within 32 steps, with full RAX equal
to the successful raw result, RDI zero, the ABI return postconditions,
and D unchanged. The only data read is the linkage slot. Prove the
precondition inhabited for each x. The intended invariant after initializing
or incrementing the count and shifting j times is RAX = j and
RDI = ⌊x / 128ʲ⌋, with ZF testing that remainder. For group count g the
expected costs are 4 for g = 1 and 3g + 2 otherwise. Include the
reachable NOP at 11. Prove decode and termination without assuming
agreement, a predecoded path, or a successful Sail step.

**Codec.** [Entry and return][call] use RDI for the buffer, RSI for the
input word or result address, and RSP for scratch. Other modeled fields
start at zero. Observe EAX for put/helper and AL for get. Each call resets
registers. Only caller state threads through round trips. [Layout][mem]
requires a nine-byte buffer, an eight-byte result and eighteen bytes for
scratch plus linkage, disjoint and within the unsigned address space.
The backing array need not cover all of them. [Execution][run] checks
whole spans against the array and a region. Loads need an initialized
byte. Stores initialize one or eight bytes. The error result does not
expose partial state. Fuel counts markers including the return.

For a successful ISA comparison fix ordinary sequential RAM, canonical
addresses, sufficient backing and read/write permissions, an initialized
slot, and initialized bytes wherever get reads. Initialization and region
tags are IR metadata. Relate contents where initialized, track newly
initialized bytes and preserve every untouched cell and incoming event.
Retain data access kind, address, width, value and order, assigning regions
from the layout. Normalize byte effects to whole accesses. Discharge the
linkage postconditions separately. Do not equate layout, uninitialized,
bounds or fuel diagnostics with architectural exceptions.

- Public two-byte put stores offset 1 before 0. The nine-byte path
  stores offsets 8 down to 0. The other helper paths save and reverse
  scratch digits. Get reads through the terminating byte or the ninth
  byte and stores a little-endian word. Bit 63 set means **9 written,
  9 consumed, 10 groups**. An arbitrary get input need not be canonical.
- [Packet 59][packet] (`80 64 24 f6 7f`) reads the marked scratch
  byte at operation 3, clears it at 5, and re-reads it at 6, 8 and 10
  for SF, ZF and PF. Sail computes the flags from the result.
  Full raw trace equality with Sail therefore fails on scratch paths.
- [`projectPut?`][project] first demands equality of the entire outcome
  with `Expected.put`. It then skips precisely three events starting at
  incoming prefix length + digits + 2 on the scratch paths. This guard
  cannot serve as an assumed correctness premise. Prove the projection
  locally from packet execution, matching address RSP−10, width, value,
  legality and order. Preserve the first read, store, every copy read
  (even an identical one), and all other events. No such erasure is
  allowed for exact raw-to-target trace claims.

## Evidence by revision

The first two rows are local. The others are separately pinned public
developments. Their theorem statements and executable checks apply to
those revisions. They are not added as dependencies here.

| Scope | Kernel result | Tests, assumptions and remaining limits |
|---|---|---|
| [#10153 length][lenproof] | `finished` succeeds with RDI < 2⁶⁴ and fuel ≥ 32, returning RDI = 0 and RAX = group count. `length_eq` preserves the caller for all words. `group_count` characterizes the least positive g with x < 128ᵍ. `measured_eq_ten_iff` characterizes g = 10. | [Checks][lencheck] include edited packets and fuel boundaries. The theorem starts at the fixed raw instruction list. |
| [#10154 codec][codecproof] | `validated`, `decode_code`, `decode_iff`, `invokeChecked_code` establish admission and invocation of the exact packet list. | [Validation][decode] checks structural constraints, then admission requires literal equality. Its “decode” is a packet check. [Checks][codeccheck] include faults, mutations and a 133-marker path. These theorems do not establish all-input termination or codec correctness. |
| [#10155 short paths][short] | Public put for x < 16,384 and public get under `shortInput`, including modeled faults and overlong pairs. Bounds of 12 and 16 markers. Successful canonical short round trips recover the word. | Two initialized continuation bytes are outside the get premise. The direct helper and longer paths require separate proofs. |
| [#10156 length targets][lengthtargets] | Internal successful lowering preserves the raw trace/result for representable initial registers at arbitrary PC and fuel. The generated Sail dispatcher for the original graph preserves PC, RDI, RAX and ZF, with a bounded all-input count theorem. | VeIR replay soundness is conditional on success. Its all-input theorem needs per-block agreement, a valid entry and initial invariant. The emitted graph lacks that agreement proof. External comparisons are finite. |
| [#10157 symbolic paths][paths] | Uses raw length and codec admission results. | Z3 checks 20 path intervals for both canonical round trips, all UInt64, in one fixed layout with 80 absent cells and empty history. Includes the post-put state and unprojected trace. Trusted exporter, symbolic evaluator, specification and solver. No kernel theorem for all widths, arbitrary get, faults or other layouts. |
| [#10158 codec targets][codectargets] | Internal lowering preserves exact trace, result and first fault at all fuels. Generated Sail checks include region tests, wide stores and PC 59. VeIR connects bounded successful returns to its interpreters and proves span guards. | Full external graph equivalence remains open. [Replay][codecguide] checks layouts, mutations, faults and full traces on selected calls. External inputs have 64-bit fields and at most 80 backing cells. |

### Oracle and observation results on separate revisions

These four review-ready PR heads are **absent from the #10154 base**.
Source links fix the revisions. The local replay covers only the base.

- [#10169](https://github.com/hiloopai/silmaril-lean/pull/10169) · [`00195814` · length][length-oracle]. The
  [certificate][length-cert] uniquely fixes the 33 bytes, effects, choice
  counts, fetch slices and rejection outside the supported rows.
  [Admission][length-admit] requires exact packets and complete byte-span
  coverage. Changing the entry shift from 7 to 8 changes the [C result][length-edit]
  for 128 from 2 to 1. With both image literals changed and the table
  held fixed, the [fetch obligation][shift-proof] fails. For all UInt64
  inputs, incoming RAX and Boolean ZF, a healthy
  entry at 0, RSP = 8, a readable little-endian link below 2⁴⁷ and fuel
  ≥ 32 suffice for return. The loop proves the RAX restrictions at the
  NOP and ADD. `retired` gives RIP = link, RSP = 16 and ZF = true.
  Both runs agree on RDI and RAX and preserve caller data. Full flag
  equality fails for OF. Input-domain inclusion, numerical monotonicity
  of length and stability after success are separate theorems.
- [#10174](https://github.com/hiloopai/silmaril-lean/pull/10174) · [`443583ae` · request programs][order]. On a common admitted
  domain, translation preserves and reflects behavior-set inclusion for
  finite choices and sequences of length, short put and short get.
  Suffixes must cover successful prefix states. Exact outcomes include
  first modeled faults. Completed codec calls use individual fuel witnesses
  excluding exhaustion. [Attempted-step prefix growth and stability][fuel]
  concern increasing budgets. The reference here is the request semantics.
- [#10193](https://github.com/hiloopai/silmaril-lean/pull/10193) · [`f006cef5` · short codec][short-oracle]. Independent admission
  binds all 784 bytes and the exact candidate packets. The [row guards][rows]
  check fetch prefixes, windows, edges and pop. They cannot validate
  arbitrary effects or counts. Five [axiom-free certificate equalities][columns]
  check the image and complete compact tables against extracted literals.
  Put covers 0–16,383. Get covers initialized inputs terminating within
  two bytes, including overlong pairs. The [profile][codec-trust] fixes
  initial RAX/RCX/RDX/flags to zero, buffer/result at 16/32, RSP = 72,
  link = 4096 and ≥ 80 cells at base zero. The return-slot reads are
  checked separately. Calls preserve RAM and event history between
  invocations and reset registers. Theorems cover successful calls at
  sufficient fuel, round trips and behavioral order. Rejection outside
  this domain establishes no ISA fault.
- [#10195](https://github.com/hiloopai/silmaril-lean/pull/10195) · [`7486e649` · PC 59][mask]. On the fixed raw image and
  internal graph, projection hides exactly three post-store reads per
  completed mask, preserving other events, frames and first IR faults
  at every fuel. Get is unchanged. The local replacement guard checks
  five bytes and packet syntax at a supplied PC. The [slice check][slice]
  is external. The short oracle never reaches this packet.

**Remaining trust.** Neither oracle theorem assumes a correct Ghidra
lift or a successful candidate run. Both use tables derived from
independent REMS execution. Sail-to-C compilation, the Harvard adapters,
restricted C evaluation, coverage of undefined choices and reification
remain external. The [length extractor][length-trust] retains fetch and data
read logs and checks that fresh AF/OF choices and arbitrary non-ZF
flags do not affect the projected rows. The [short extractor][codec-trust]
uses an earlier adapter, bypasses read printing and suppresses write
printing. Both project away diagnostics assuming inert, total logging.
See [stock defaults](oracle.md#undefined-values). Hashes, regeneration
and kernel replay cannot prove extraction fidelity. Independent execution
of the longer codec and scratch mask, ISA exceptions, and full external
backend refinement remain open.

### Tool and trust boundaries

- Local [Lean toolchain](../../../lean-toolchain) is
  `nightly-2026-11-05` (compiler `67dafde474fbaf278d6d7f822068549bf6e532fa`).
  The [isolated Lake project](../lakefile.toml) has no package dependencies.
  The transitive axiom checks allow only `propext`, `Classical.choice`
  and `Quot.sound`. Kernel replay checks proof terms against the
  definitions. Executable tests additionally rely on their runtimes.
- [Sail 0.20.3-binary][archive] reports compiler
  `60695b1ea377048f0adc39c62671cd099b2ed9f6`. The installer hashes the
  platform archive, including plugins, library, C runtime and bundled Z3.
  The [IR proof script][sailproof] uses
  [lean-sail `e4745c82`][leansail] with the repository Lean version.
  The [codec target][sailcodec] uses packed memory, initialization and
  explicit bounds checks. Trust the artifact generation and runtime
  only to the extent they are not connected by a theorem. These
  generated programs implement raw graphs. They do not fetch x86 bytes.
- [VeIR `4888294e`][veir] uses Lean `v4.35.0-rc4` and its own Lake pins.
  [Length][veirlen] guards wide shifts against poison.
  [Codec][veircodec] uses separate byte and initialization objects,
  65-bit span checks, and a target-step cap in addition to marker fuel.
  Undefined behavior, observed poison or driver failure must never count
  as a successful comparison. Serialization, parsing, emitted graph
  identity, initial state, memory encoding and target-step sufficiency
  all need justification.
- [Symbolic checks][paths] use a separate Z3 installation (reference
  Debian `4.13.3-1`). Query results, matching concrete cases, artifact
  hashes and successful compilation are test evidence. None replays an
  x86 correspondence proof in the kernel.

## Replay

From the repository root, with Python 3.10+, GNU binutils, Git and the
pinned Lean toolchain on PATH, use a clean checkout of the public
reference. The static checker needs no Sail compiler or network once
that checkout exists.

```sh
set -eu
ref=$(mktemp -d)
git init -q "$ref"
git -C "$ref" fetch -q --depth=1 https://github.com/rems-project/sail-x86-from-acl2 \
  0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf
git -C "$ref" checkout -q --detach FETCH_HEAD
cd tools/ghidra-varint
python3 -I assumptions/check.py "$ref"
./codec/check.sh
lake env leanchecker --fresh Silmaril.Machine.Ghidra.Varint.Thms
lake env leanchecker --fresh Silmaril.Machine.Ghidra.Varint.Codec.Thms
```

[The checker](check.py) verifies the two manifest hashes and their
entries, the REMS commit and tracked source changes, and the table
against committed dispatch text. It reads the fixture syntax and
objdump output for the pinned files only. It checks contiguous spans,
direct edges and return packets, follows both branch outcomes and
checks PC 59 access indices. Three in-memory edits bypass the hashes
to test rejection of a branch displacement, a missing return load
and a missing scratch read. `--table` prints the table for review.
This test depends on the parser, Git, Python and GNU objdump.
It does not evaluate the Sail tables, decode guards or branch predicates.

Expected totals are 10/194 markers, 98/1,994 raw operations excluding
markers, and 9/181 graph-reachable markers for length/codec respectively.
The isolated Lean suite checks 37 round trips per encoder entry.
For tool reproduction see [the two byte builds and lifts](../codec/README.md)
and [oracle generation](oracle.md#tool-evidence). For future oracle tests,
require failures on missing fetch bytes, altered immediates or jump
targets, bad linkage and insufficient fuel. Exercise both length returns,
the longest loop, differing undefined bits, identical numeric code/data
addresses if supported, and a scratch path with a pre-existing event prefix.

[parent]: https://github.com/hiloopai/silmaril-lean/tree/d5cb755f119d5d11e1347ef465808807fe1207a2/tools/ghidra-varint
[sqlite]: https://www.sqlite.org/2025/sqlite-amalgamation-3500400.zip
[lenrun]: ../../../Silmaril/Machine/Ghidra/Varint/PCode.lean
[length]: ../../../Silmaril/Machine/Ghidra/Varint/Defs.lean
[run]: ../../../Silmaril/Machine/Ghidra/Varint/Codec/Run.lean
[call]: ../../../Silmaril/Machine/Ghidra/Varint/Codec/Defs.lean
[mem]: ../../../Silmaril/Machine/Ghidra/Varint/Codec/Memory.lean
[packet]: ../../../Silmaril/Machine/Ghidra/Varint/Codec/Fixture.lean#L191-L207
[project]: ../../../Silmaril/Machine/Ghidra/Varint/Codec/Trials.lean#L14-L27
[lenproof]: ../../../Silmaril/Machine/Ghidra/Varint/Thms.lean
[lencheck]: ../../../Silmaril/Machine/Ghidra/Varint/Checks.lean
[codecproof]: ../../../Silmaril/Machine/Ghidra/Varint/Codec/Thms.lean
[decode]: ../../../Silmaril/Machine/Ghidra/Varint/Codec/Decode.lean
[codeccheck]: ../../../Silmaril/Machine/Ghidra/Varint/Codec/Checks.lean
[short]: https://github.com/hiloopai/silmaril-lean/blob/4262be912ce4c6f6bc2f304336d1e064a61127b7/Silmaril/Machine/Ghidra/Varint/Short/Thms.lean
[lengthtargets]: https://github.com/hiloopai/silmaril-lean/blob/fcb93b6147203a248058bb645f11bc5ff7d69a22/tools/ghidra-varint/backends/README.md#what-is-proved
[paths]: https://github.com/hiloopai/silmaril-lean/blob/6a392755d899033a3e68f5ea3701e9a08b40bf46/tools/ghidra-varint/paths/README.md
[codectargets]: https://github.com/hiloopai/silmaril-lean/blob/afc39bf533f2790e3b013983824d2e43bd021895/tools/ghidra-varint/backends/codec/README.md#proof-boundary
[codecguide]: https://github.com/hiloopai/silmaril-lean/blob/afc39bf533f2790e3b013983824d2e43bd021895/tools/ghidra-varint/backends/codec/README.md
[archive]: https://github.com/hiloopai/silmaril-lean/blob/fcb93b6147203a248058bb645f11bc5ff7d69a22/tools/ghidra-varint/backends/sail/toolchain.sh
[sailproof]: https://github.com/hiloopai/silmaril-lean/blob/fcb93b6147203a248058bb645f11bc5ff7d69a22/tools/ghidra-varint/backends/sail/prove.sh
[leansail]: https://github.com/rems-project/lean-sail/tree/e4745c82fe329f162700020dcd31da6b342473b9
[sailcodec]: https://github.com/hiloopai/silmaril-lean/blob/afc39bf533f2790e3b013983824d2e43bd021895/tools/ghidra-varint/backends/codec/sail/README.md
[veir]: https://github.com/opencompl/veir/tree/4888294eb0bd4acba85ba530f57408b356160f05
[veirlen]: https://github.com/hiloopai/silmaril-lean/blob/fcb93b6147203a248058bb645f11bc5ff7d69a22/tools/ghidra-varint/backends/veir/README.md#proof-boundary
[veircodec]: https://github.com/hiloopai/silmaril-lean/blob/afc39bf533f2790e3b013983824d2e43bd021895/tools/ghidra-varint/backends/codec/veir/README.md#fuel-and-proofs
[length-oracle]: https://github.com/hiloopai/silmaril-lean/blob/00195814bdfff9f1a8f26ff3f0f8c2b38d97e7a4/Silmaril/Machine/Ghidra/Oracle/Thms.lean
[length-cert]: https://github.com/hiloopai/silmaril-lean/blob/00195814bdfff9f1a8f26ff3f0f8c2b38d97e7a4/Silmaril/Machine/Ghidra/Oracle/Binding.lean
[length-admit]: https://github.com/hiloopai/silmaril-lean/blob/00195814bdfff9f1a8f26ff3f0f8c2b38d97e7a4/Silmaril/Machine/Ghidra/Oracle/Packets.lean#L110
[length-trust]: https://github.com/hiloopai/silmaril-lean/blob/00195814bdfff9f1a8f26ff3f0f8c2b38d97e7a4/tools/ghidra-varint/oracle/TRUST.md
[order]: https://github.com/hiloopai/silmaril-lean/blob/443583aec493c4b007de05c3883194e8f66fc667/Silmaril/Machine/Ghidra/Varint/Monotonicity/Thms.lean
[fuel]: https://github.com/hiloopai/silmaril-lean/blob/443583aec493c4b007de05c3883194e8f66fc667/Silmaril/Machine/Ghidra/Varint/Monotonicity/Thms.lean#L157-L197
[short-oracle]: https://github.com/hiloopai/silmaril-lean/blob/f006cef5449e872c28e5f3961374860f52446f61/Silmaril/Machine/Ghidra/Varint/CodecOracle/Thms.lean
[rows]: https://github.com/hiloopai/silmaril-lean/blob/f006cef5449e872c28e5f3961374860f52446f61/Silmaril/Machine/Ghidra/Varint/CodecOracle/Table.lean
[columns]: https://github.com/hiloopai/silmaril-lean/blob/f006cef5449e872c28e5f3961374860f52446f61/tools/ghidra-varint/codec-oracle/certificate.py
[codec-trust]: https://github.com/hiloopai/silmaril-lean/blob/f006cef5449e872c28e5f3961374860f52446f61/tools/ghidra-varint/codec-oracle/README.md
[mask]: https://github.com/hiloopai/silmaril-lean/blob/7486e64976a8fbc0fa59b1ac51629f1632799a51/Silmaril/Machine/Ghidra/Backends/Codec/Observation/Thms.lean
[slice]: https://github.com/hiloopai/silmaril-lean/blob/7486e64976a8fbc0fa59b1ac51629f1632799a51/tools/ghidra-varint/observation/check.sh
[length-edit]: https://github.com/hiloopai/silmaril-lean/blob/00195814bdfff9f1a8f26ff3f0f8c2b38d97e7a4/tools/ghidra-varint/oracle/test_run.py#L70-L74
[shift-proof]: https://github.com/hiloopai/silmaril-lean/blob/00195814bdfff9f1a8f26ff3f0f8c2b38d97e7a4/Silmaril/Machine/Ghidra/Oracle/Run.lean#L29-L33
