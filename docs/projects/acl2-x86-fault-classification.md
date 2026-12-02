# Logical x86 fault-record classification

Lean checks the certified translated bodies of `X86ISA::PAGE-FAULT-P/1`
and `X86ISA::GENERAL-INTERRUPT-P/1` over every standard ACL2 object.
The typed lowering checks the lambda formals, argument positions, and
package-qualified calls. The predicates reuse the total cons-spine length,
proper-list test, and integer range operations. The signed predicate uses
the existing checked 48-bit specialization, and the unsigned predicate
checks the native body at the two widths used here, 8 and 64.
[Lean equations][proof] · [Pinned native definitions][fixture]

- A page-fault record is a proper three-element list with the keyword
  `:PAGE-FAULT`, an integer in `[0, 2^64)`, and an integer in
  `[-2^47, 2^47)`.
- A general-interrupt record is a proper two-element list with the keyword
  `:INTERRUPT` and an integer in `[0, 256)`.

The predicates return ACL2 T or NIL. Dotted tails, wrong-package symbols,
excess entries, fractions, and out-of-range integers are included in
the checked cases. The proof concerns classification of the first
record selected by `HANDLE-FAULTS`. Its success branch can reuse the
checked `!FAULT/2` and `!MS/2` writers. The missing equations are the
returned error/state pairs from `HANDLE-PAGE-FAULT/2` and
`HANDLE-GENERAL-INTERRUPT/2`. Both handlers reach
`SETUP-INTERRUPT-HANDLER1/2`, which
reads an IDT entry and can access other descriptors, switch stacks,
and write the stack and registers. The full operation stays external.
[Pinned handler source][faults]

## Remaining step bindings

These counts traverse the pinned literal logical-call snapshot and
include the root. A recursive declaration is counted once per root's
reachable set. The counts measure dependencies in that snapshot.
The step, run and halted theorem domains are unchanged.
[Lean frontier][frontier] · [Pinned closure][closure]

| Binding | Direct calls | Reachable declarations | Recursive declarations | Admission boundary |
| --- | ---: | ---: | ---: | --- |
| `X86ISA::EVEX-DECODE-AND-EXECUTE/7` | 25 | 295 | 23 | The root is nonrecursive. It uses the memory read below and generated EVEX dispatch. The closure reaches constrained `CPUID-FLAG-FN/5`. [EVEX source][evex] |
| `X86ISA::GET-PREFIXES/6` | 21 | 257 | 24 | The root has a self-edge measured by `NFIX CNT`, with `ZP CNT` stopping the scan. It also needs `RME08$INLINE/5`, the prefix table and packed setters. [Prefix source][prefixes] |
| `X86ISA::HANDLE-FAULTS/1` | 13 | 339 | 24 | The root handles one record. Recursion is downstream, including the list predicates and byte-oriented memory reads and writes. [Fault source][faults] |
| `X86ISA::ONE-BYTE-OPCODE-EXECUTE/9` | 79 | 1308 | 73 | The generated root is nonrecursive. Its dispatch reaches per-opcode definitions, two-byte decoding, and constrained `CPUID-FLAG-FN/5` and `CREATE-UNDEF/1`. [Generating event][dispatch] |
| `X86ISA::RME08$INLINE/5` | 11 | 240 | 22 | The generated root is nonrecursive. `EA-TO-LA$INLINE/5` and segment checks precede `RML08/3`. The latter reaches recursive byte and address-translation helpers. [Generating event][rme] · [Linear read][rml] |
| `X86ISA::VEX-DECODE-AND-EXECUTE/7` | 26 | 468 | 30 | The root is nonrecursive. It uses the memory read and generated VEX dispatch. Its closure reaches both constrained declarations. [VEX source][vex] |

## Reproduce

Use the certified ACL2 8.7 checkout at
`bc6f4f49e81a0711214a8d91f0d06e0e084d2204` with `X86ISA_EXEC=nil`.
The exporter verifies the machine certificate and reads the current
logical world. The checker compares all seven exported signatures and
translated body digests with the pinned closure. Native observations
evaluate only the two pure record predicates.
[Certification instructions](acl2-x86isa.md#reproduce)

```sh
scratch=$(mktemp -d)
python3 -I tools/acl2-x86isa/check_fault_classification.py --checkout "$acl2_source" --emit "$scratch/first.json"
python3 -I tools/acl2-x86isa/check_fault_classification.py --checkout "$acl2_source" --emit "$scratch/second.json"
cmp "$scratch/first.json" "$scratch/second.json"
cmp "$scratch/first.json" corpus/acl2/x86-fault-classification/acl2-8.7.json
make check CHECK_TARGETS='+Silmaril.Logic.ACL2.X86Run.Status.FaultClassification.Tests +Silmaril.Logic.ACL2.X86Run.WithStep.Frontier.Tests +Silmaril.Logic.ACL2.X86Run.WithStep.Tests'
python3 -I tools/acl2-x86isa/check_closure_dependencies.py --lean
```

[proof]: ../../Silmaril/Logic/ACL2/X86Run/Status/FaultClassification/Thms.lean
[fixture]: ../../corpus/acl2/x86-fault-classification/acl2-8.7.json
[frontier]: ../../Silmaril/Logic/ACL2/X86Run/WithStep/Frontier/Thms.lean
[closure]: ../../corpus/acl2/x86-dependencies/step-closure.json
[faults]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/x86isa/machine/interrupt-servicing.lisp#L194-L260
[evex]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/x86isa/machine/evex-opcodes-dispatch.lisp#L201
[prefixes]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/x86isa/machine/get-prefixes.lisp#L63
[dispatch]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/x86isa/machine/x86.lisp#L81
[rme]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/x86isa/machine/top-level-memory.lisp#L435
[rml]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/x86isa/machine/linear-memory.lisp#L1352
[vex]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/x86isa/machine/vex-opcodes-dispatch.lisp#L203
