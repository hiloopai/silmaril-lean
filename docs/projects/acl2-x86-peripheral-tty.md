# Logical x86 TTY buffer operations

Lean checks the pinned translated equations for `X86ISA::READ-TTY/1`
and `X86ISA::WRITE-TTY/2` over all standard ACL2 objects. The proofs
reuse the total XR, XW, record repair and reconstruction equations.
The source checker validates the stobj signatures and translated
bodies against the pinned closure, and compares both scalar slots
with the certified logical schema. [Lean equations][proof] · [Native fixture][fixture]

The two buffer fields use NIL indices and NIL defaults. Their
`X86-ELEM-FIX` branches both call the pinned `TTY-BUFFER-FIX/1`.
A proper list of unsigned bytes survives unchanged, including NIL.
An invalid element or dotted tail fixes the entire buffer to NIL.
The operator uses the existing checked `TTY-BUFFERP` recursion.

`READ-TTY` returns the proper ACL2 list `(NIL state)` when XR
returns NIL. Otherwise it returns the CAR and the state returned by
writing the CDR back through the input updater. A byte of integer
zero is distinct from NIL. `WRITE-TTY` conses its argument onto the
output buffer and then applies the output updater. An off-guard
argument can fix the entire result buffer to NIL, deleting its
stored entry under the usual XW rules. The observations include
empty and nonempty input, zero and 255, an oversized or fractional
byte, malformed fields and dotted record tails. [ACL2 operations][source] · [Buffer fix][buffer]

These equations concern the logical buffers. The clock continuation
still supplies READ-TTY and WRITE-TTY explicitly. X86-EXEC-PERIPHERALS
and the other six step frontier bindings are unchanged.
[Clock continuation](acl2-x86-peripheral-clock.md)

## Reproduce

Use the pinned certified ACL2 8.7 checkout at
`bc6f4f49e81a0711214a8d91f0d06e0e084d2204` with `X86ISA_EXEC=nil`.
The native driver evaluates the certified translated bodies,
redirecting the four checked public stobj wrappers to their logical
targets. [Certification instructions](acl2-x86isa.md#reproduce)

```sh
scratch=$(mktemp -d)
python3 -I tools/acl2-x86isa/check_peripheral_tty.py --checkout "$acl2_source" --emit "$scratch/first.json"
python3 -I tools/acl2-x86isa/check_peripheral_tty.py --checkout "$acl2_source" --emit "$scratch/second.json"
cmp "$scratch/first.json" "$scratch/second.json"
cmp "$scratch/first.json" corpus/acl2/x86-peripheral-tty/acl2-8.7.json
python3 -I tools/acl2-x86isa/check_peripheral_tty.py
python3 -I tests/acl2/check_peripheral_tty.py
lake build --wfail +Silmaril.Logic.ACL2.X86Run.Status.PeripheralTTY.Tests
```

[proof]: ../../Silmaril/Logic/ACL2/X86Run/Status/PeripheralTTY/Thms.lean
[fixture]: ../../corpus/acl2/x86-peripheral-tty/acl2-8.7.json
[source]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/x86isa/machine/x86.lisp#L124-L156
[buffer]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/x86isa/machine/tty.lisp#L83-L104
