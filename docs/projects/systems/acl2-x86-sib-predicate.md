# Logical x86 SIB predicate

`X86ISA::X86-DECODE-SIB-P/2` is a pure predicate on the ModR/M
object and the 16-bit-address flag. Its only non-control callees are
the generated ModR/M projections. Both already have the shape
supported by Lean's generic fixed-width projection. The pinned
translated bodies apply `LOGHEAD 8` to the input before selecting
bits 6–7 for mod and bits 0–2 for r/m.
[Generated ModR/M event][modrm] · [Predicate event][sib]

The predicate returns T exactly when the flag is NIL, r/m is 4, and
mod differs from 3. Every non-NIL flag is true in ACL2, including the
integer zero. The fixed input is the low byte of the logical integer
fix, so negative and oversized integers wrap and nonintegers supply
zero to both projections. The Lean equations lower the actual
translated bodies, including lambda formals and actuals, and resolve
each call by package, name, and arity. The same interpretation uses
the checked `LOGHEAD`, `PART-SELECT-WIDTH-LOW`, `EQL`, and `NOT`.
[Current frontier composition](acl2-x86-step-frontier.md) ·
[Predicate and projection equations][thms]

## The 17 roots after RIP admission

These are the exact ordered external identities from the checked frontier
after RIP admission. The pinned links identify the source definitions
or the events that generate the translated names. All links are at ACL2
8.7 commit `bc6f4f49e81a0711214a8d91f0d06e0e084d2204`.
[Prior checked frontier][before] · [Pinned closure][closure]

| Root | Arity | Source event |
| --- | ---: | --- |
| `X86ISA::!EVEX-PREFIXES->BYTE0$INLINE` | 2 | [EVEX-PREFIXES defbitstruct][evex-fields] |
| `X86ISA::!EVEX-PREFIXES->BYTE1$INLINE` | 2 | [EVEX-PREFIXES defbitstruct][evex-fields] |
| `X86ISA::!VEX-PREFIXES->BYTE0$INLINE` | 2 | [VEX-PREFIXES defbitstruct][vex-fields] |
| `X86ISA::!VEX-PREFIXES->BYTE1$INLINE` | 2 | [VEX-PREFIXES defbitstruct][vex-fields] |
| `X86ISA::ADD-TO-*IP$INLINE` | 4 | [ADD-TO-*IP][add-ip] |
| `X86ISA::EVEX-DECODE-AND-EXECUTE` | 7 | [EVEX-DECODE-AND-EXECUTE][evex] |
| `X86ISA::GET-PREFIXES` | 6 | [GET-PREFIXES][prefixes] |
| `X86ISA::HANDLE-FAULTS` | 1 | [HANDLE-FAULTS][faults] |
| `X86ISA::ONE-BYTE-OPCODE-EXECUTE` | 9 | [Generated one-byte dispatch][dispatch] |
| `X86ISA::ONE-BYTE-OPCODE-MODR/M-P$INLINE` | 2 | [ONE-BYTE-OPCODE-MODR/M-P][has-modrm] |
| `X86ISA::READ-*IP$INLINE` | 2 | [READ-*IP][read-ip] |
| `X86ISA::RME08$INLINE` | 5 | [Unsigned 8-bit GEN-READ-FUNCTION event][rme08] |
| `X86ISA::SELECT-ADDRESS-SIZE$INLINE` | 3 | [SELECT-ADDRESS-SIZE][address-size] |
| `X86ISA::VEX-DECODE-AND-EXECUTE` | 7 | [VEX-DECODE-AND-EXECUTE][vex] |
| `X86ISA::X86-DECODE-SIB-P` | 2 | [X86-DECODE-SIB-P][sib] |
| `X86ISA::X86-EXEC-PERIPHERALS` | 1 | [X86-EXEC-PERIPHERALS][peripherals] |
| `X86ISA::X86-OPERATION-MODE` | 1 | [X86-OPERATION-MODE][mode] |

## Remaining proof obligations

Only `X86ISA::X86-DECODE-SIB-P/2` leaves the frontier. The step and run
defining equations and `X86-RUN-HALTED` still hold for all standard
objects with interpretations of the other 16 roots. The four prefix
updaters share the unproved total `PART-INSTALL-WIDTH-LOW` case.
The one-byte ModR/M classifier needs the ACL2 array lookup and its
mode-specific constant tables. `READ-*IP` and `SELECT-ADDRESS-SIZE`
share the segment-attribute read path. `ADD-TO-*IP` needs the segment
limit read and canonical-address predicate. `X86-OPERATION-MODE`
depends on `64-BIT-MODEP`. Recursive prefix collection, effective-memory
reads, fault handling, peripherals, and the three dispatch roots
remain supplied bindings. This slice covers the logical SIB predicate
and its projection helpers. Machine execution and raw stobj
correspondence are outside that scope.
[Exact Lean frontier][frontier] · [Historical dependency audit](acl2-x86-frontier-audit.md)

## Verify

Use the pinned certified checkout with `X86ISA_EXEC=nil` from the
[x86isa certification instructions](acl2-x86isa.md#reproduce).
The native driver evaluates only the predicate, projections and fix
on small values. Tests cover all mod values at r/m = 4, a different
r/m, NIL/T and non-Boolean flags, wrapping, and noninteger inputs.

```sh
work=$(mktemp -d)
python3 -I tools/acl2-x86isa/check_sib_predicate.py --checkout "$acl2_source" --emit "$work/first.json"
python3 -I tools/acl2-x86isa/check_sib_predicate.py --checkout "$acl2_source" --emit "$work/second.json"
cmp "$work/first.json" "$work/second.json"
cmp "$work/first.json" corpus/acl2/x86-sib-predicate/acl2-8.7.json
python3 -I tests/acl2/check_frontier_dependencies.py
PYTHONSAFEPATH=1 make check CHECK_TARGETS='+Silmaril.Logic.ACL2.X86Run.WithStep.Frontier.Tests +Silmaril.Logic.ACL2.X86Run.WithStep.Tests'
python3 -I tools/acl2-x86isa/check_closure_dependencies.py --lean
```

[before]: https://github.com/hiloopai/silmaril-lean/blob/30e4fab1ea655bfc932515c1b06fe7dadc17d73c/Silmaril/Logic/ACL2/X86Run/WithStep/Frontier/Thms.lean#L27-L45
[closure]: ../../../corpus/acl2/x86-dependencies/step-closure.json
[thms]: ../../../Silmaril/Logic/ACL2/X86Run/WithStep/Sib/Thms.lean
[frontier]: ../../../Silmaril/Logic/ACL2/X86Run/WithStep/Frontier/Thms.lean
[evex-fields]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/x86isa/utils/structures.lisp#L369
[vex-fields]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/x86isa/utils/structures.lisp#L106
[modrm]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/x86isa/utils/structures.lisp#L467
[add-ip]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/x86isa/machine/decoding-and-spec-utils.lisp#L201
[evex]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/x86isa/machine/evex-opcodes-dispatch.lisp#L201
[prefixes]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/x86isa/machine/get-prefixes.lisp#L63
[faults]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/x86isa/machine/interrupt-servicing.lisp#L236
[dispatch]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/x86isa/machine/x86.lisp#L81
[has-modrm]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/x86isa/machine/prefix-modrm-sib-decoding.lisp#L2198
[read-ip]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/x86isa/machine/decoding-and-spec-utils.lisp#L134
[rme08]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/x86isa/machine/top-level-memory.lisp#L435
[address-size]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/x86isa/machine/decoding-and-spec-utils.lisp#L783
[vex]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/x86isa/machine/vex-opcodes-dispatch.lisp#L203
[sib]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/x86isa/machine/prefix-modrm-sib-decoding.lisp#L2480
[peripherals]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/x86isa/machine/x86.lisp#L159
[mode]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/x86isa/machine/modes.lisp#L161
