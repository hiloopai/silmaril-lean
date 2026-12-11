# Logical x86 peripheral physical write

The checked prefix of `X86ISA::X86-EXEC-PERIPHERALS/1` now reaches
the state passed to the clock and TTY continuation. The proof uses the
two `APP-VIEW` calls from the pinned body. The first call returns
the original state when its result is non-NIL. On the other branch,
the timestamp phase runs, the second call reads the updated state,
and the physical write uses the original narrowed increment at
address 256. [Pinned peripheral source][peripherals] · [Timestamp phase](acl2-x86-peripheral-counter.md)

Lean proves that a timestamp write preserves the exact logical
`APP-VIEW` value on all standard objects. The underlying record lemma
preserves the read of a distinct key when the fixed value is the
deletion default or satisfies its field predicate. The proof checks
sorted entry insertion, replacement and deletion, followed by
reconstruction around the original bad tail. `NFIX` discharges the
timestamp value condition. The same lemma shows that byte writes,
then both wider writes, preserve the view. The second `APP-VIEW`
test therefore remains NIL whenever the first one was NIL.
[Record read after writing a distinct key][record] · [View and prefix equations][equations]

## Physical write

The actual `WM-LOW-64/3` uses its logical `APP-VIEW` test, fixes the
address with `IFIX`, and writes the low then high 32-bit parts at the
fixed address and at that address plus four. Each
`WM-LOW-32$INLINE/3` checks the view and writes four little-endian
byte slices using the public `!MEMI/3` and its generated
`!MEMI$A/3` logical body. The latter sends the unchanged index to
`XW` at key `:MEM`, where the selected fix is `LOGHEAD 8 (IFIX value)`
and zero is the sparse deletion default. All equations have total
`Object` domains and preserve the source branches. Address guards,
the raw child stobj, and memory allocation are outside the proof.
[Physical write source][physical] · [Memory field declaration][mem] · [Lean equations][equations]

The generated Lean source keeps the complete translated peripheral
body and a prefix projection that replaces the clock/TTY continuation
with its newly bound state. `phase_equation` checks that projection
with the timestamp and physical write interpretations. The
`peripherals_early_return` theorem checks the **complete** body under
non-NIL `APP-VIEW`, regardless of the supplied clock and TTY operations.
The open calls in that suffix are `!FAULT/2`, `!LAST-CLOCK-EVENT/2`,
`LAST-CLOCK-EVENT/1`, `MEMI/2`, `READ-TTY/1`, `RFLAGS/1`,
`RFLAGSBITS->INTF$INLINE/1`, and `WRITE-TTY/2`, all in package
`X86ISA`. All seven step bindings remain external, and the step,
run, and halted theorems retain their all-object domains.
[Translated bodies][source] · [Subsequent clock proof](acl2-x86-peripheral-clock.md) · [Exact seven-binding inventory](acl2-x86-peripheral-counter.md)

## Reproduce

Use the certified ACL2 8.7 checkout at
`bc6f4f49e81a0711214a8d91f0d06e0e084d2204` with `X86ISA_EXEC=nil`.
The native driver evaluates the certified write bodies on small sparse
records, inlining the nested `WM-LOW-32$INLINE` body and using the
generated logical `$A` targets for the public stobj calls. It evaluates
the full peripheral body only in the early-return cases. The other
cases compare the prefix, both view observations, and the sparse write,
including malformed records, dotted tails, byte deletion, off-guard
addresses, and noninteger values. [Certification instructions](acl2-x86isa.md#reproduce) · [Native fixture][fixture]

```sh
scratch=$(mktemp -d)
python3 -I tools/acl2-x86isa/check_peripheral_write.py --checkout "$acl2_source" --emit "$scratch/first.json"
python3 -I tools/acl2-x86isa/check_peripheral_write.py --checkout "$acl2_source" --emit "$scratch/second.json"
cmp "$scratch/first.json" "$scratch/second.json"
cmp "$scratch/first.json" corpus/acl2/x86-peripheral-write/acl2-8.7.json
python3 -I tests/acl2/check_frontier_dependencies.py
PYTHONSAFEPATH=1 make check CHECK_TARGETS='+Silmaril.Logic.ACL2.X86Run.Status.PeripheralWrite.Tests +Silmaril.Logic.ACL2.X86Run.Status.Timestamp.Tests +Silmaril.Logic.ACL2.X86Run.WithStep.Frontier.Tests +Silmaril.Logic.ACL2.X86Run.WithStep.Tests +Silmaril.Logic.ACL2.X86Step.Tests'
python3 -I tools/acl2-x86isa/check_closure_dependencies.py --lean
```

[peripherals]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/x86isa/machine/x86.lisp#L159-L204
[physical]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/x86isa/machine/physical-memory.lisp#L384-L582
[mem]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/x86isa/machine/state.lisp#L572-L579
[equations]: ../../../Silmaril/Logic/ACL2/X86Run/Status/PeripheralWrite/Thms.lean
[record]: ../../../Silmaril/Logic/ACL2/X86Run/Status/RecordUpdate/Thms.lean
[source]: ../../../Silmaril/Logic/ACL2/X86Run/Status/PeripheralWrite/Source.lean
[fixture]: ../../../corpus/acl2/x86-peripheral-write/acl2-8.7.json
