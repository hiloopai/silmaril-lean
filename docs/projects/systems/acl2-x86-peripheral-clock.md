# Logical x86 peripheral clock transition

The pinned clock phase starts with the state returned by the timestamp
and physical-write phase. It reads `LAST-CLOCK-EVENT` from that state.
The translated conditional tests, in order, that the count is strictly
greater than 100000, RFLAGS bit 9 is one, the inhibit flag is NIL, the
byte at index 264 is unequal to integer zero, and `FAULT` is NIL.
ACL2 conditionals test equality with NIL. A stored integer-zero fault
therefore suppresses the event. [Clock source][clock] · [Physical-write proof](acl2-x86-peripheral-write.md)

If the condition is NIL, the clock writes the count plus one. If the
condition is non-NIL, it resets the count to zero, reads `FAULT` from
that returned state, and writes the fault list obtained by consing
`(:INTERRUPT 32)` onto the result. The distinct-key record theorem proves
that the reset preserves the exact fault value. This makes the cons
tail NIL on the event branch. Lean checks both the isolated clock
transition and the prefix from the original `APP-VIEW` test through
the clock result over all standard objects. [Lean equations][thms]

## Dependencies checked in this slice

| Pinned logical declaration | Correspondence |
| --- | --- |
| `X86ISA::LAST-CLOCK-EVENT/1` and `LAST-CLOCK-EVENT$A/1` | Scalar XR at `:LAST-CLOCK-EVENT` with NIL index and zero default |
| `X86ISA::!LAST-CLOCK-EVENT/2` and `!LAST-CLOCK-EVENT$A/2` | XW uses `NFIX` and deletes the zero default |
| `X86ISA::RFLAGS/1` and `RFLAGS$A/1` | Scalar XR at `:RFLAGS` with NIL index and default 2 |
| `X86ISA::RFLAGSBITS->INTF$INLINE/1` and `RFLAGSBITS-FIX$INLINE/1` | One-bit selection at offset 9 after `LOGHEAD 32` |
| `X86ISA::MEMI/2` and `MEMI$A/2` | XR at `:MEM` with the supplied index and zero default |
| `X86ISA::!FAULT/2` and `!FAULT$A/2` | Scalar XW at `:FAULT` with identity fix and NIL deletion default |

The checker compares the translated signatures and body hashes with
the pinned step closure, and the fields with the certified logical
schema and existing record rules. The logical operations use the
checked record repair and reconstruction. No guard premises are
needed for the reader, writer, or phase equations. [Fixture][fixture] ·
[Closure][closure] · [State fields][state] · [Generated flags][flags]

## TTY continuation at the clock stage

At this stage, the typed interpretation of the complete peripheral body takes
`X86ISA::READ-TTY/1` and `X86ISA::WRITE-TTY/2` as its supplied
operations. The output path checks the marker at index 1017, reads
the byte at 1016, clears the marker, and calls `WRITE-TTY`. The input
path checks the marker at 1019, uses both result slots of `READ-TTY`,
and writes the byte at 1018 and the marker at 1019 when the byte is
non-NIL. The remaining proofs need the generated `TTY-IN` and
`TTY-OUT` accessors and updaters, the selected `TTY-BUFFER-FIX/1`
branches, and the translated cons result of `READ-TTY`. The native
driver stops before either TTY call. [TTY definitions][tty] · [Field declarations][state]

`X86ISA::X86-EXEC-PERIPHERALS/1` and the other six step bindings remain
external. The step and run equations and the halted theorem retain
their all-object domains. [Seven-binding inventory at the clock stage](acl2-x86-peripheral-counter.md) ·
[Complete peripheral equation](acl2-x86-peripherals.md)

## Reproduce

Use the pinned certified ACL2 8.7 checkout at
`bc6f4f49e81a0711214a8d91f0d06e0e084d2204` with `X86ISA_EXEC=nil`.
The driver projects the exact translated binding before the TTY
continuation and checks its public accessor aliases before calling
their logical targets. Observations cover the strict threshold, each
suppression condition, flag wrapping and fixing, zero deletion,
off-guard values, malformed records, bad tails, and the outer view
return. [Certification instructions](acl2-x86isa.md#reproduce)

```sh
scratch=$(mktemp -d)
python3 -I tools/acl2-x86isa/check_peripheral_clock.py --checkout "$acl2_source" --emit "$scratch/first.json"
python3 -I tools/acl2-x86isa/check_peripheral_clock.py --checkout "$acl2_source" --emit "$scratch/second.json"
cmp "$scratch/first.json" "$scratch/second.json"
cmp "$scratch/first.json" corpus/acl2/x86-peripheral-clock/acl2-8.7.json
python3 -I tests/acl2/check_frontier_dependencies.py
PYTHONSAFEPATH=1 make check CHECK_TARGETS='+Silmaril.Logic.ACL2.X86Run.Status.PeripheralClock.Tests +Silmaril.Logic.ACL2.X86Run.Status.PeripheralWrite.Tests +Silmaril.Logic.ACL2.X86Run.Status.Timestamp.Tests +Silmaril.Logic.ACL2.X86Run.WithStep.Frontier.Tests +Silmaril.Logic.ACL2.X86Run.WithStep.Tests +Silmaril.Logic.ACL2.X86Step.Tests'
python3 -I tools/acl2-x86isa/check_closure_dependencies.py --lean
```

[clock]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/x86isa/machine/x86.lisp#L159-L204
[tty]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/x86isa/machine/x86.lisp#L124-L156
[state]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/x86isa/machine/state.lisp
[flags]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/x86isa/utils/structures.lisp#L520-L547
[thms]: ../../../Silmaril/Logic/ACL2/X86Run/Status/PeripheralClock/Thms.lean
[fixture]: ../../../corpus/acl2/x86-peripheral-clock/acl2-8.7.json
[closure]: ../../../corpus/acl2/x86-dependencies/step-closure.json
