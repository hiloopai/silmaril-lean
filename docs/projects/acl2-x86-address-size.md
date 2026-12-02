# Logical x86 address-size selector

`X86ISA::SELECT-ADDRESS-SIZE$INLINE/3` returns a width in bytes. Its
translated logical body tests the mode with `EQL` against zero and
uses ACL2 truth for the address override. Every object other than NIL
is true, including integer zero. The other-mode branch reads CS
through the generated `SEG-HIDDEN-ATTRI/2` and projects D.
[Pinned selector][select] · [Translated bodies and observations][fixture]

| Mode and CS.D | NIL override | Non-NIL override |
| --- | ---: | ---: |
| Mode equals integer 0 | 8 | 4 |
| Other mode and D equals integer 1 | 4 | 2 |
| Other mode and D differs from integer 1 | 2 | 4 |

The public reader calls `SEG-HIDDEN-ATTRI$A`, whose logical body is
`XR :SEG-HIDDEN-ATTR index state`. The selector supplies the pinned CS
index, integer 1. The reader preserves the index object as given.
The existing sparse record repair and lookup apply to the full
standard object domain. This field has an unsigned 16-bit predicate
and an integer-zero default. The descriptor fix uses `LOGHEAD 16`
and the generated D projection selects one bit at offset 10.
[Field declaration][state] · [Descriptor generator][descriptor] ·
[Reader and projection equations][thms]

The all-object case theorem gives the table above. On records rejected
by `X86REC-P`, the reader returns zero and the non-64-bit branch
uses the last row. Native observations check a valid entry with
an atomic bad tail, a rejected nested record, a different segment
index, an out-of-range value, and a noninteger stored value. Direct
D observations cover negative and oversized integers and noninteger
objects.
[Existing logical record repair](acl2-x86-logical-schema.md#total-persistent-reader-admission) ·
[Native fixture][fixture]

## Frontier and scope

The only removed binding is
`X86ISA::SELECT-ADDRESS-SIZE$INLINE/3`, taking the frontier from 12 to
11. The step and run equations and `X86-RUN-HALTED` retain the
all-object domain with the other bindings supplied. `X86-OPERATION-MODE/1`
still requires `64-BIT-MODEP`. That path shares the segment-attribute
reader, and it also needs `MSRI`, the 12-bit fix, and the CS.L and
IA32_EFER.LMA projections. The present proof covers the selector and
its reader and D projection. Instruction execution and raw stobj
correspondence remain outside its scope.
[Exact Lean frontier][frontier] · [Mode predicate][mode]

## Reproduce

Use the pinned ACL2 8.7 checkout and certified x86isa books with
`X86ISA_EXEC=nil` from the [certification instructions](acl2-x86isa.md#reproduce).
The native driver evaluates the logical selector and helpers on small
objects. The offline checker compares each translated body and signature
to the pinned closure, checks the field metadata, and rejects source
mutations.

```sh
work=$(mktemp -d)
python3 -I tools/acl2-x86isa/check_address_size.py --checkout "$acl2_source" --emit "$work/first.json"
python3 -I tools/acl2-x86isa/check_address_size.py --checkout "$acl2_source" --emit "$work/second.json"
cmp "$work/first.json" "$work/second.json"
cmp "$work/first.json" corpus/acl2/x86-address-size/acl2-8.7.json
python3 -I tests/acl2/check_frontier_dependencies.py
PYTHONSAFEPATH=1 make check CHECK_TARGETS='+Silmaril.Logic.ACL2.X86Run.WithStep.Frontier.Tests +Silmaril.Logic.ACL2.X86Run.WithStep.Tests'
python3 -I tools/acl2-x86isa/check_closure_dependencies.py --lean
```

[select]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/x86isa/machine/decoding-and-spec-utils.lisp#L783
[state]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/x86isa/machine/state.lisp#L377
[descriptor]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/x86isa/utils/segmentation-structures.lisp#L164
[mode]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/x86isa/machine/modes.lisp#L80
[fixture]: ../../corpus/acl2/x86-address-size/acl2-8.7.json
[thms]: ../../Silmaril/Logic/ACL2/X86Run/WithStep/AddressSize/Thms.lean
[frontier]: ../../Silmaril/Logic/ACL2/X86Run/WithStep/Frontier/Thms.lean
