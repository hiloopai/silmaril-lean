# Pinned logical X86 field schema

The ACL2 8.7 world behind this inventory is the certified
`projects/x86isa/machine/x86` closure at
`bc6f4f49e81a0711214a8d91f0d06e0e084d2204` with `X86ISA_EXEC=nil`.
In `machine/state.lisp`, a `MAKE-EVENT` passes the field declarations from
`X86ISA::*X86ISA-STATE*` to `RSTOBJ2::DEFRSTOBJ`, dropping documentation
rows. The cached expansion contains the foundation `DEFSTOBJ X86$C`
and `DEFABSSTOBJ-EVENTS X86`. The exporter checks the cached foundation
against the live event and matches each recognizer, constructor and
export tuple against native `absstobj-tuples-lst`.
[State generator][state] · [DEFRSTOBJ definitions][generator] · [World export][export]

The 42 field rows retain the resolved declaration, key, foundation layout,
generated signatures, and any child stobj. The foundation slot order
comes from the cached `DEFSTOBJ`; ACL2's own `defstobj-template` supplies
the generated foundation names. Each public method's translated body
calls its recorded logical method, which supplies the field key to `XR`
or `XW`. The input and output stobj signatures distinguish those logical
implementations from the public and foundation procedures. `CREATE-X86$A`
returns NIL, the empty logical persistent record. The foundation
event is marked non-executable in this profile. The `MEM` descriptor has
a logical capacity of `4503599627370496` bytes, and its foundation contains
a `BIGMEM::MEM` child with separate reader and writer bridges.
[Exact field rows][fixture] · [Previously checked record model][records]

## Coverage and priority

The #5445 positional schema covered unbounded integer scalars and fixed
arrays of unbounded integers. None of the pinned X86 fields have those
exact types. The Boolean extension covers the six Boolean scalars in
the positional schema. The other 36 fields require bounded scalar or
array elements (25), predicate-typed scalars (7), unrestricted objects
(3), or a child stobj (1). Existing persistent-record element predicates
and defaults match the inventory for all 42 fields. That comparison
checks the element layer. It leaves array capacity, updater fixes, and
the persistent-to-foundation relation as separate concerns.
[Compiled schema][slot] · [Field-rule checker][checker]

The generated report assigns each role its shortest literal-logical-call
distance from the existing 24-root step closure. A null distance means
the operation is outside that pinned closure. Seven field operations
are immediate roots.

| Public operation | Positional field support | Remaining public operation proof |
| --- | --- | --- |
| `APP-VIEW/1` | Boolean | Persistent reader |
| `ENABLE-PERIPHERALS/1` | Boolean | Persistent reader |
| `HANDLE-EXCEPTIONS/1` | Boolean | Persistent reader |
| `INHIBIT-INTERRUPTS-ONE-INSTRUCTION/1` | Boolean | Persistent reader |
| `!INHIBIT-INTERRUPTS-ONE-INSTRUCTION/2` | Boolean | Persistent writer and fix |
| `!MS/2` | Unrestricted object missing | Persistent writer |
| `RIP/1` | Signed 48-bit scalar missing | Persistent reader |

The report records the earlier MS and FAULT reader agreement and this
PR's APP-VIEW foundation checks by operation. Other entries are marked
unproved. Literal reachability is the scope of the prioritization.
[Step closure](acl2-x86-step-closure.md) · [Checker and report command][checker]

## Checked projection

Lean checks the pinned `APP-VIEW$CP`, `APP-VIEW$C`, and
`UPDATE-APP-VIEW$C` bodies against the Boolean slot predicate, total
`NTH`, and total `UPDATE-NTH`. The projection index comes from the
checked field order and is also present in both exported bodies.
Read-after-write holds for arbitrary logical objects. Recognition
preservation assumes a recognized positional record and the selected
Boolean slot in its schema, and writes an ACL2 Boolean. The next public
reader obligation is agreement with persistent `XR :APP-VIEW NIL` on
the encoded record. The proof covers the foundation projection only.
Live or raw execution and the full `X86-CORR` relation are outside this
correspondence.
[Selected proof][proofs] · [Logical EQ and BOOLEANP][booleanp]

## Reproduce

Use the pinned SBCL ACL2 build and `machine/x86` certificate from the
[certification instructions](acl2-x86isa.md#reproduce). Native export is
opt-in and uses the certified closure. Offline checking reads metadata
and five selected logical bodies. The Lean suite uses small logical
objects and builds no full-size X86 arrays.

```sh
work=$(mktemp -d)
python3 -I tools/acl2-x86isa/check_logical_schema.py --checkout "$acl2_source" --emit "$work/first.json"
python3 -I tools/acl2-x86isa/check_logical_schema.py --checkout "$acl2_source" --emit "$work/second.json"
cmp "$work/first.json" "$work/second.json"
cmp "$work/first.json" corpus/acl2/x86-logical-schema/acl2-8.7.json
python3 -I tools/acl2-x86isa/check_logical_schema.py --report "$work/prioritized-fields.json"
python3 -I tests/acl2/check_logical_schema.py
lake build --wfail +Silmaril.Logic.ACL2.X86Schema.Tests +Silmaril.Logic.ACL2.Standard.FixedLayout.Tests
```

The schema SHA-256 is
`33a7676848586fdedbd2ad0891ca73f17ae566fafc4fa47be849e27d45d76258`.
The selected-source and mutation checks include field order, type, method
arity, stobj direction, child metadata, and the read/write projection.
The Lean target audits its public declarations and dependencies against
the repository's three-axiom ceiling.

[state]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/x86isa/machine/state.lisp#L662
[generator]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/centaur/defrstobj2/defrstobj.lisp#L1185
[export]: ../../tools/acl2-x86isa/logical-schema.lisp
[fixture]: ../../corpus/acl2/x86-logical-schema/acl2-8.7.json
[checker]: ../../tools/acl2-x86isa/check_logical_schema.py
[records]: acl2-x86-status.md
[slot]: ../../Silmaril/Logic/ACL2/Standard/FixedLayout/Schema/Defs.lean
[proofs]: ../../Silmaril/Logic/ACL2/X86Schema/Thms.lean
[booleanp]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/axioms.lisp#L2073
