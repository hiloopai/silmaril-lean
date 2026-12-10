# Logical x86 peripheral timestamp phase

The starting point is the seven bindings of `remaining_entries_exact`
after the one-byte ModR/M metadata query. The counts below include
primitive call sites deduplicated by name and arity. Reach counts include
the root and traverse only declarations and edges present in the
pinned closure snapshot. They measure the exported graph.
[Lean frontier][frontier] · [Pinned closure][closure]

| Exact external binding | Direct edges | Reachable nodes | Pinned boundary |
| --- | ---: | ---: | --- |
| `X86ISA::EVEX-DECODE-AND-EXECUTE/7` | 25 | 295 | Prefix-field decoding and `RME08$INLINE/5` precede `EVEX-0F-EXECUTE/10`, `EVEX-0F38-EXECUTE/10` and `EVEX-0F3A-EXECUTE/10`. `CPUID-FLAG-FN` is unresolved in the snapshot. [EVEX source][evex] |
| `X86ISA::GET-PREFIXES/6` | 21 | 257 | Self-recursion on `NFIX CNT`, with `RME08$INLINE/5`, `GET-ONE-BYTE-PREFIX-ARRAY-CODE/1`, seven packed prefix setters and a four-slot result. [Prefix source][prefixes] |
| `X86ISA::HANDLE-FAULTS/1` | 13 | 339 | The empty/non-cons branch returns the input. Other branches reach `HANDLE-PAGE-FAULT/2`, `HANDLE-GENERAL-INTERRUPT/2` and `!FAULT/2` with a local error/state result. [Fault source][faults] |
| `X86ISA::ONE-BYTE-OPCODE-EXECUTE/9` | 79 | 1308 | The generated dispatch contains per-opcode definitions, feature tests and `TWO-BYTE-OPCODE-DECODE-AND-EXECUTE/7`. `CPUID-FLAG-FN` and `CREATE-UNDEF` are unresolved in the snapshot. [Generating event][dispatch] |
| `X86ISA::RME08$INLINE/5` | 11 | 240 | The unsigned eight-bit read expands through `EA-TO-LA$INLINE/5`, segment permission checks and `RML08/3`. Its result carries a flag, a byte and state. [Generating event][rme] · [Linear read][rml] |
| `X86ISA::VEX-DECODE-AND-EXECUTE/7` | 26 | 468 | Prefix and ModR/M metadata and `RME08$INLINE/5` precede `VEX-0F-EXECUTE/10`, `VEX-0F38-EXECUTE/10` and `VEX-0F3A-EXECUTE/10`. `CPUID-FLAG-FN` and `CREATE-UNDEF` are unresolved in the snapshot. [VEX source][vex] |
| `X86ISA::X86-EXEC-PERIPHERALS/1` | 23 | 142 | After the timestamp phase, the root reaches `WM-LOW-64/3`, `MEMI/2` and `!MEMI/3`, the clock-event and fault paths, and `WRITE-TTY/2` and `READ-TTY/1`. [Peripheral source][peripherals] · [Physical read/write source][physical] |

All seven declarations take logical x86 state in their final argument
and produce state in their final result slot. The slot counts come
from the certified `stobjs-out` metadata, with one slot for the five
state-only results. The graph preserves recursion and source
dependencies. Admission requires proofs beyond the graph.
[Certified signatures][closure]

## Checked increment

The pinned `X86-EXEC-PERIPHERALS` exits early when `APP-VIEW` is true.
Its other branch starts by reading the timestamp, adding one with
ACL2 `BINARY-+`, applying `N64$INLINE`, and writing the result back.
The exporter records the actual translated body. The checker matches
its digest and extracts the two nested bindings for this phase. It
keeps the original lambda formals and actuals, and replaces the
remaining continuation with the freshly bound state. Lean checks
the resulting term and proves `advance_equation` for every standard
object. [Certified body and projection][fixture] · [Lean equations][thms]

The public and abstract scalar wrappers use the `:TIME-STAMP-COUNTER`
key with a NIL index. The record field accepts naturals, reads zero
for rejected or missing records, and uses `NFIX` for stores and zero
as the sparse deletion default. Its natural domain includes values
above `2^64 - 1`. The timestamp phase applies the separate
`LOGHEAD 64` body through `N64$INLINE`, so an accepted
`2^64 - 1` wraps to zero and deletes that entry. Malformed values and
atomic tails use the existing logical repair and reconstruction
equations. [Field declaration][field] · [Lean equations][thms]

The subsequent physical-write proof checks the next `APP-VIEW`
test and its `WM-LOW-64/3` branch. The full peripheral result also
needs the clock interrupt and TTY memory paths.
[Physical write and early return](acl2-x86-peripheral-write.md)

All seven bindings remain external. The step and run
equations and `X86-RUN-HALTED` keep their existing all-object domains.
[Current step frontier](acl2-x86-step-frontier.md)

## Reproduce

Use the certified ACL2 8.7 checkout at
`bc6f4f49e81a0711214a8d91f0d06e0e084d2204` with `X86ISA_EXEC=nil`.
The native observations call only the abstract timestamp read and
write and `N64` on small objects. They include wraparound, oversized
stored naturals, off-guard writes, rejected records, and atomic tails.
[Certification instructions](acl2-x86isa.md#reproduce)

```sh
scratch=$(mktemp -d)
python3 -I tools/acl2-x86isa/check_peripheral_counter.py --checkout "$acl2_source" --emit "$scratch/first.json"
python3 -I tools/acl2-x86isa/check_peripheral_counter.py --checkout "$acl2_source" --emit "$scratch/second.json"
cmp "$scratch/first.json" "$scratch/second.json"
cmp "$scratch/first.json" corpus/acl2/x86-peripheral-counter/acl2-8.7.json
python3 -I tests/acl2/check_frontier_dependencies.py
PYTHONSAFEPATH=1 make check CHECK_TARGETS='+Silmaril.Logic.ACL2.X86Run.Status.Timestamp.Tests +Silmaril.Logic.ACL2.X86Run.WithStep.Frontier.Tests +Silmaril.Logic.ACL2.X86Run.WithStep.Tests +Silmaril.Logic.ACL2.X86Step.Tests'
python3 -I tools/acl2-x86isa/check_closure_dependencies.py --lean
```

[frontier]: ../../../Silmaril/Logic/ACL2/X86Run/WithStep/Frontier/Thms.lean
[closure]: ../../../corpus/acl2/x86-dependencies/step-closure.json
[fixture]: ../../../corpus/acl2/x86-peripheral-counter/acl2-8.7.json
[thms]: ../../../Silmaril/Logic/ACL2/X86Run/Status/Timestamp/Thms.lean
[evex]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/x86isa/machine/evex-opcodes-dispatch.lisp#L201
[prefixes]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/x86isa/machine/get-prefixes.lisp#L63
[faults]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/x86isa/machine/interrupt-servicing.lisp#L236
[dispatch]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/x86isa/machine/x86.lisp#L81
[rme]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/x86isa/machine/top-level-memory.lisp#L435
[rml]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/x86isa/machine/linear-memory.lisp#L1352
[vex]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/x86isa/machine/vex-opcodes-dispatch.lisp#L203
[peripherals]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/x86isa/machine/x86.lisp#L159-L204
[physical]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/x86isa/machine/physical-memory.lisp#L561
[field]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/x86isa/machine/state.lisp#L596-L598
