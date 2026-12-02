# Logical x86 instruction-pointer read

The pinned `X86ISA::READ-*IP$INLINE/2` binds the logical RIP value
before testing the mode with `EQL`. Lean lowers the certified body,
including its lambda bindings and the exact call names and arities.
The checked equation holds for every mode and state object.
[Pinned query][read] · [Translated bodies and observations][fixture]

| Mode and CS.D | Result |
| --- | --- |
| Mode equals integer 0 | The original signed RIP value |
| Mode equals integer 1 and D equals integer 1 | The low 32 bits of RIP |
| Mode equals integer 1 and D differs from integer 1 | The low 16 bits of RIP |
| Every other mode object | Integer zero |

The compatibility branch reads CS at index 1 and reuses the
checked `SEG-HIDDEN-ATTRI` and D projection. Both generated width
conversions have separate equations. On every object, `N16` and
`N32` produce the Euclidean remainder of its integer fix modulo
`2^16` and `2^32`, respectively. Negative integers therefore
produce their unsigned low bits, and nonintegers contribute zero.
[Width generators][widths] · [CS reader and D projection](acl2-x86-address-size.md) ·
[Lean equations][thms]

The existing persistent RIP read uses integer zero after record
rejection. A separate Lean theorem shows that every mode returns
zero on a rejected record. Native observations include the two
signed 48-bit endpoints, one-past values, negative RIP in both
compatibility branches, malformed stored values, absent or
misindexed CS data, and an accepted entry spine with an atomic
bad tail. Direct width observations cover wrap points and
noninteger objects. [Persistent RIP read](acl2-x86-logical-schema.md#persistent-rip-reader) ·
[Native fixture][fixture]

## Frontier and scope

Only `X86ISA::READ-*IP$INLINE/2` leaves the frontier, taking it from
10 to 9. The step and run equations and `X86-RUN-HALTED` retain their
all-object domain with the other bindings supplied. `ADD-TO-*IP$INLINE/4`
remains external. Its checked equation still needs the
`SEG-HIDDEN-LIMITI` reader, the canonical-address predicate, and the
logical multiple-value success and error cases. This slice covers a
logical query and its width conversions. Instruction execution and
raw stobj correspondence are outside its scope.
[Exact Lean frontier][frontier] · [Pointer addition source][add]

## Reproduce

Use the pinned ACL2 8.7 checkout and certified x86isa books with
`X86ISA_EXEC=nil` from the [certification instructions](acl2-x86isa.md#reproduce).
The native export evaluates only logical queries and conversions. The
offline checker compares each body and signature to the pinned closure
and checks the fixture digests for the RIP and descriptor dependencies.

```sh
work=$(mktemp -d)
python3 -I tools/acl2-x86isa/check_read_ip.py --checkout "$acl2_source" --emit "$work/first.json"
python3 -I tools/acl2-x86isa/check_read_ip.py --checkout "$acl2_source" --emit "$work/second.json"
cmp "$work/first.json" "$work/second.json"
cmp "$work/first.json" corpus/acl2/x86-read-ip/acl2-8.7.json
python3 -I tests/acl2/check_frontier_dependencies.py
PYTHONSAFEPATH=1 make check CHECK_TARGETS='+Silmaril.Logic.ACL2.X86Run.WithStep.Frontier.Tests +Silmaril.Logic.ACL2.X86Run.WithStep.Tests'
python3 -I tools/acl2-x86isa/check_closure_dependencies.py --lean
```

[read]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/x86isa/machine/decoding-and-spec-utils.lisp#L134
[add]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/x86isa/machine/decoding-and-spec-utils.lisp#L201
[widths]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/x86isa/utils/utilities.lisp#L290
[fixture]: ../../corpus/acl2/x86-read-ip/acl2-8.7.json
[thms]: ../../Silmaril/Logic/ACL2/X86Run/WithStep/ReadIp/Thms.lean
[frontier]: ../../Silmaril/Logic/ACL2/X86Run/WithStep/Frontier/Thms.lean
