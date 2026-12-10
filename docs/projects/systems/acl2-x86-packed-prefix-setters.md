# Logical VEX and EVEX packed-field setters

The pinned ACL2 8.7 world gives each setter its own translated wrapper
with lexical bindings for the value and container. In all four,
`8BITS-FIX` applies `LOGHEAD 8` to the incoming value. The container
has its own fix, and the final call passes a quoted field width and
offset to `BITOPS::PART-INSTALL-WIDTH-LOW$INLINE`.
[VEX generator input][vex] · [EVEX generator input][evex] · [Pinned translated bodies][fixture]

| Exact root | Arity | Container fix | Field width | Bit offset |
| --- | ---: | --- | ---: | ---: |
| `X86ISA::!EVEX-PREFIXES->BYTE0$INLINE` | 2 | `LOGHEAD 32` | 8 | 0 |
| `X86ISA::!EVEX-PREFIXES->BYTE1$INLINE` | 2 | `LOGHEAD 32` | 8 | 8 |
| `X86ISA::!VEX-PREFIXES->BYTE0$INLINE` | 2 | `LOGHEAD 24` | 8 | 0 |
| `X86ISA::!VEX-PREFIXES->BYTE1$INLINE` | 2 | `LOGHEAD 24` | 8 | 8 |

Lean lowers each wrapper and each fix separately. Its common Bitops
implementation matches the translated logical body, which applies
`IFIX` to the payloads and `NFIX` to the bounds. It masks the old
field out and inserts the shifted low bits of the replacement.
The generic per-bit theorem proves that a bit inside the naturally
fixed field comes from the truncated replacement and every other bit
comes from the integer-fixed container. The fixed-width specialization
applies the generated container fix before preserving other bits.
[Bitops definition][part-install] · [General update law][bit-update] · [Source equations][thms]

The equations cover every standard ACL2 object. Noninteger values and
containers contribute zero to the respective fixes. Negative and
oversized integers take their low bits. For the generic update, a
negative or noninteger offset becomes zero. A width with natural fix
zero leaves the integer-fixed container intact. Native comparisons
exercise these cases, including a signed container and offset 130.
The 32-bit EVEX and 24-bit VEX fixes give different results for the
same oversized carrier. [Native fixture][fixture]

## Frontier and scope

The four table entries are the only removals from the
[16-root frontier after SIB](acl2-x86-sib-predicate.md#remaining-proof-obligations).
The remaining 12 declarations retain their existing names and arities.
The step and run equations and `X86-RUN-HALTED` retain the all-object
domain with those remaining bindings supplied by the caller. This
slice covers packed-field operations and their shared logical helper.
Instruction execution and raw state correspondence remain outside
its scope. [Exact Lean frontier][frontier]

## Reproduce

Use the pinned ACL2 checkout and certified x86isa books with
`X86ISA_EXEC=nil` from the [certification instructions](acl2-x86isa.md#reproduce).
The native driver calls only the logical setters and their shared
Bitops helper on small objects. Offline checks compare source with
the fixture and reject mutations of the identities, layouts and fixes.

```sh
work=$(mktemp -d)
python3 -I tools/acl2-x86isa/check_packed_prefix_setters.py --checkout "$acl2_source" --emit "$work/first.json"
python3 -I tools/acl2-x86isa/check_packed_prefix_setters.py --checkout "$acl2_source" --emit "$work/second.json"
cmp "$work/first.json" "$work/second.json"
cmp "$work/first.json" corpus/acl2/x86-packed-prefix-setters/acl2-8.7.json
python3 -I tests/acl2/check_frontier_dependencies.py
PYTHONSAFEPATH=1 make check CHECK_TARGETS='+Silmaril.Logic.ACL2.X86Run.WithStep.Frontier.Tests +Silmaril.Logic.ACL2.X86Run.WithStep.Tests'
python3 -I tools/acl2-x86isa/check_closure_dependencies.py --lean
```

[vex]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/x86isa/utils/structures.lisp#L106
[evex]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/x86isa/utils/structures.lisp#L369
[part-install]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/centaur/bitops/part-install.lisp#L77
[fixture]: ../../../corpus/acl2/x86-packed-prefix-setters/acl2-8.7.json
[bit-update]: ../../../Silmaril/Logic/ACL2/Standard/BitUpdate/Thms.lean
[thms]: ../../../Silmaril/Logic/ACL2/X86Run/WithStep/PackedSetters/Thms.lean
[frontier]: ../../../Silmaril/Logic/ACL2/X86Run/WithStep/Frontier/Thms.lean
