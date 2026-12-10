# Complete logical x86 peripheral equation

The checked step now binds `X86ISA::X86-EXEC-PERIPHERALS/1` to the typed
interpretation of its complete pinned translated body. Both TTY calls are
interpreted by the all-standard-Object equations for their own pinned bodies.
The existing timestamp, physical-write, clock, and persistent record operations
supply the other calls. The application-view branch returns the original object
before any of these transitions. [Lean equations][equations] · [ACL2 source][source]

The continuation is projected in Lean from the single-state lambda applied to
the clock result. The checker resolves each lexical variable and named call in
that projection. The continuation proof checks these state transitions.

- The output path tests the byte at 1017 against integer zero. When set,
  it reads 1016 from the incoming object, clears 1017, and prepends the
  byte to the logical output buffer in the object returned by the clear.
- The input path checks 1019 on the object returned by the output path.
  If the slot is free, it extracts `MV-NTH 0` and `MV-NTH 1` from the same
  `READ-TTY` result. A NIL byte returns the second slot. Every other byte,
  including integer zero, is written at 1018 on that returned object.
  The marker at 1019 is then set on the object returned by that write.

The proof compares the continuation's operation table with the complete
body's table. It uses the original translated body as the step binding.
The six remaining external name/arity pairs are `EVEX-DECODE-AND-EXECUTE/7`,
`GET-PREFIXES/6`, `HANDLE-FAULTS/1`, `ONE-BYTE-OPCODE-EXECUTE/9`,
`RME08$INLINE/5`, and `VEX-DECODE-AND-EXECUTE/7`, all in `X86ISA`.
Adding back the unary peripheral binding recovers the previous ordered
seven-pair list. The step and run equations and `X86-RUN-HALTED` retain
their all-object domains. [Frontier equations][frontier]

These are logical object equations. The source export uses the certified
translated definitions, their public-to-logical stobj wrappers, and authored
sparse objects. Its observations cover application view, clock increment and
reset, overlapping input and output, busy and empty input, bytes 0 and 255,
malformed fields and a dotted state tail. [Native fixture][fixture]

## Reproduce

Use the certified ACL2 8.7 checkout at
`bc6f4f49e81a0711214a8d91f0d06e0e084d2204` with `X86ISA_EXEC=nil`.
The driver checks the exact native peripheral and TTY signatures and bodies
against their earlier pinned exports. Native reproduction is opt-in.
[Certification instructions](acl2-x86isa.md#reproduce)

```sh
scratch=$(mktemp -d)
python3 -I tools/acl2-x86isa/check_peripherals_total.py --checkout "$acl2_source" --emit "$scratch/first.json"
python3 -I tools/acl2-x86isa/check_peripherals_total.py --checkout "$acl2_source" --emit "$scratch/second.json"
cmp "$scratch/first.json" "$scratch/second.json"
cmp "$scratch/first.json" corpus/acl2/x86-peripherals-total/acl2-8.7.json
python3 -I tools/acl2-x86isa/check_peripherals_total.py
python3 -I tests/acl2/check_peripherals_total.py
lake build --wfail +Silmaril.Logic.ACL2.X86Run.Status.Peripherals.Tests +Silmaril.Logic.ACL2.X86Run.WithStep.Frontier.Tests
python3 -I tools/acl2-x86isa/check_closure_dependencies.py --lean
```

[equations]: ../../../Silmaril/Logic/ACL2/X86Run/Status/Peripherals/Thms.lean
[frontier]: ../../../Silmaril/Logic/ACL2/X86Run/WithStep/Frontier/Thms.lean
[fixture]: ../../../corpus/acl2/x86-peripherals-total/acl2-8.7.json
[source]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/x86isa/machine/x86.lisp#L158-L204
