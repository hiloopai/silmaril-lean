# Logical x86 operation mode

The pinned `X86ISA::X86-OPERATION-MODE/1` returns integer 0 when
`64-BIT-MODEP` returns true and integer 1 otherwise. The predicate
tests IA32_EFER.LMA and CS.L for equality to integer 1. The Boolean
and mode equations hold for every standard ACL2 object.
[Pinned mode definitions][mode] · [Translated bodies and observations][fixture]

The predicate reads `MSRI` at the model's IA32_EFER index, integer 0.
The generated wrapper calls `MSRI$A`, whose body is
`XR :MSR index state`. The checked logical reader preserves its index
object and reuses sparse record lookup and repair. The MSR field's
value predicate is unsigned 64-bit and its default is integer zero.
ACL2's public live interface checks index guards, so the off-guard
index observations call the generated logical `MSRI$A` body.
[MSR field declaration][msr] · [Index generation][indices] · [Reader equations][thms]

`N12$INLINE` applies `LOGHEAD 12` before the EFER projection.
The generated EFER fix also selects the low 12 bits and LMA selects
one bit at offset 10. The existing segment-attribute reader supplies
CS at index 1. The generated CS.L projection selects one bit at offset
9 after the 16-bit descriptor fix already checked for the address-size
selector. The typed equations preserve the translated lambda bindings
and resolve each call by package, name and arity.
[Fixed-width conversions][n12] · [EFER field layout][efer] · [Descriptor layout][descriptor] ·
[Reused CS reader and descriptor fix](acl2-x86-address-size.md)

If the record recognizer rejects the input, sparse lookup returns
the defaults and the mode is 1. Native observations distinguish LMA
from LME and CS.L from CS.D, exercise both indices, include a valid
64-bit register value above the `N12` range, and check improper tails,
wrong ordering, nested records and malformed entries. Direct helper
observations include negative integers, oversized integers and
noninteger objects. [Native fixture][fixture]

## Frontier and scope

Only `X86ISA::X86-OPERATION-MODE/1` leaves the frontier, reducing it
from 11 to 10. The step and run defining equations and
`X86-RUN-HALTED` retain their all-object domain and take the other
10 bindings as inputs. The proof covers the pinned logical query and
its dependencies. Processor mode transitions, instruction execution,
and raw stobj correspondence are outside this scope.
[Exact Lean frontier][frontier]

## Reproduce

Use the pinned ACL2 8.7 checkout and certified x86isa books with
`X86ISA_EXEC=nil` from the [certification instructions](acl2-x86isa.md#reproduce).
The export compares translated bodies and signatures with the pinned
closure. Its source check also verifies the previously checked CS
reader and the MSR schema and dispatcher entries.

```sh
work=$(mktemp -d)
python3 -I tools/acl2-x86isa/check_operation_mode.py --checkout "$acl2_source" --emit "$work/first.json"
python3 -I tools/acl2-x86isa/check_operation_mode.py --checkout "$acl2_source" --emit "$work/second.json"
cmp "$work/first.json" "$work/second.json"
cmp "$work/first.json" corpus/acl2/x86-operation-mode/acl2-8.7.json
python3 -I tests/acl2/check_frontier_dependencies.py
PYTHONSAFEPATH=1 make check CHECK_TARGETS='+Silmaril.Logic.ACL2.X86Run.WithStep.Frontier.Tests +Silmaril.Logic.ACL2.X86Run.WithStep.Tests'
python3 -I tools/acl2-x86isa/check_closure_dependencies.py --lean
```

[mode]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/x86isa/machine/modes.lisp#L80
[msr]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/x86isa/machine/state.lisp#L560
[indices]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/x86isa/portcullis/sharp-dot-defuns.lisp#L244
[n12]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/x86isa/utils/utilities.lisp#L290
[efer]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/x86isa/utils/structures.lisp#L737
[descriptor]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/x86isa/utils/segmentation-structures.lisp#L164
[fixture]: ../../../corpus/acl2/x86-operation-mode/acl2-8.7.json
[thms]: ../../../Silmaril/Logic/ACL2/X86Run/WithStep/OperationMode/Thms.lean
[frontier]: ../../../Silmaril/Logic/ACL2/X86Run/WithStep/Frontier/Thms.lean
