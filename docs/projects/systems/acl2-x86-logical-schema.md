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
distance from the pinned 24-root step closure snapshot. A null distance means
the operation is outside that pinned closure. Seven field operations
are immediate roots.

| Public operation | Positional field support | Remaining public operation proof |
| --- | --- | --- |
| `APP-VIEW/1` | Boolean | Reader agreement proved for the field projection below |
| `ENABLE-PERIPHERALS/1` | Boolean | Persistent reader checked and installed |
| `HANDLE-EXCEPTIONS/1` | Boolean | Persistent reader checked and installed |
| `INHIBIT-INTERRUPTS-ONE-INSTRUCTION/1` | Boolean | Persistent reader checked and installed |
| `!INHIBIT-INTERRUPTS-ONE-INSTRUCTION/2` | Boolean | Total persistent writer checked and installed |
| `!MS/2` | Unrestricted object missing | Total persistent writer checked and installed |
| `RIP/1` | Signed 48-bit scalar missing | Persistent reader |

The schema report records the earlier MS and FAULT reader agreement and
the APP-VIEW foundation checks by operation. The persistent reader
bridge has its own evidence below. Literal reachability is the scope
of the prioritization.
[Step closure](acl2-x86-step-closure.md) · [Checker and report command][checker]

## Checked projection

Lean checks the pinned `APP-VIEW$CP`, `APP-VIEW$C`, and
`UPDATE-APP-VIEW$C` bodies against the Boolean slot predicate, total
`NTH`, and total `UPDATE-NTH`. The projection index comes from the
checked field order and is also present in both exported bodies.
Read-after-write holds for arbitrary logical objects. Recognition
preservation assumes a recognized positional record and the selected
Boolean slot in its schema, and writes an ACL2 Boolean.
[Selected proof][proofs] · [Logical EQ and BOOLEANP][booleanp]

## Persistent APP-VIEW

The public `X86ISA::APP-VIEW` has the unary logical body
`(APP-VIEW$A X86)`. Its logical method has ordinary object input and
output and calls `(XR ':APP-VIEW 'NIL X86$A)`. The tuple's foundation
method is the checked `APP-VIEW$C` positional reader. The public
recognizer calls `X86$AP`. Its logical constructor `CREATE-X86$A`
returns NIL. [Selected certified bodies and signatures][app-fixture]

The extractor rebuilds the pinned generator expansion from the live
field declarations and matches its DEFSTOBJ and DEFABSSTOBJ-EVENTS
against the certificate. The generator keeps `X86-CORR` local to an
encapsulate. Its APP-VIEW clause equates `APP-VIEW$A` and
`APP-VIEW$C` on the respective logical objects. The fixture keeps that
one clause and the exact creator, reader and writer obligations computed
by ACL2's DEFABSSTOBJ formula builders. The reader returns an ordinary
value, so it generates a correspondence conclusion and no state
preservation conclusion. ACL2 finds the selected reader and writer
guard transfer formulas tautological. [Generator][generator] · [ACL2 formula builders][obligations]

Lean defines the field relation using two independent projections.
On the foundation side it reads the checked positional slot. On the
persistent side it tests membership of the scalar key `(:APP-VIEW)` in
the entry spine selected by `X86REC-TO-MTR`. A missing key means T.
An accepted entry for this key can only store NIL, since the entry
recognizer enforces the Boolean type and excludes the default T.
The proof uses the strict order on accepted entries to show that XR
cannot skip a later matching key when it returns the default early.
It proves a Boolean result and equivalence of the representation
relation with the selected native correspondence clause.
`X86REC-TO-MTR` can preserve accepted entries with a non-NIL bad tail,
and the checked reader agrees with ACL2's observations on those
objects as well. [Representation relation][app-defs] · [Lean bridge][app-thms]

The creator proof covers recognition of NIL and reduces initialization
correspondence to the declared slot value T. The abstract writer
`!APP-VIEW$A` calls XW, whose record setter applies `BOOL-FIX$INLINE`
before insertion or removal. It stores NIL and omits T. The fix maps
any non-NIL object, including integer zero, to T and preserves both
Booleans. The fixture pins the generic native read-after-write formula
`XR-OF-XW-INTRA-FIELD` and recognizer preservation `X86P-XW`.
Lean proves that for a Boolean write, the projected correspondence
obligation is exactly that the persistent result exposes the written
bit. The native writer formulas and observations supply source evidence.
Full writer correspondence, the other `X86-CORR` conjuncts, and raw
stobj behavior are outside the Lean bridge. [Native writer evidence][app-fixture] · [Projected laws][app-thms]

### Total persistent reader admission

The step reader uses the persistent representation directly. Lean lowers
the package-qualified bodies of `APP-VIEW`, `APP-VIEW$A`, `XR` and the
selected lookup and recognizer helpers to arity-checked terms with the
original lexical bindings. A concrete interpretation satisfies their
equations on every standard `Object`. It reuses structural recursion
for `X86REC-GET1`, `X86REC-P`, `X86REC-P1` and `TTY-BUFFERP`, including
termination at atoms and the whole-record check before lookup. The
existing generic recursive admission stays in use for `X86-RUN`; the
reader equations follow directly from the structurally recursive
definitions.

For the two larger element dispatchers, the prior checked source
projection compares each EQL test, field identity, branch and fallback.
Lean proves that rule lookup implements the ordered EQL dispatch for
any key, including unlisted keys. The recognizer uses the existing
standard object order, environment and TLB predicates. The
`X86REC-TO-MTR` equation accounts for malformed encodings and the
distinct handling of an accepted entry spine with a bad tail. The
reader path does not invoke the writer's element fix. Lean also
checks the separately exported `BOOL-FIX$INLINE` equation.
[Reader equations][reader-thms] · [Native replay][reader-export]

Installing `X86ISA::APP-VIEW/1` reduced the historical 24-root
snapshot to 23. The persistent reader returns T on NIL, whereas the
foundation projection returns NIL. Foundation correspondence remains the
separate field-local result above. [Frontier theorems][frontier]

### Persistent Boolean scalar readers

The native schema audit and the 23-root list place
`ENABLE-PERIPHERALS/1` and `HANDLE-EXCEPTIONS/1` together at distance
zero. Both use the same default T, Boolean predicate and writer fix as
APP-VIEW. The other field-reader roots have different defaults or
element semantics. `INHIBIT-INTERRUPTS-ONE-INSTRUCTION/1` defaults to
NIL, and `RIP/1` is a signed 48-bit field with a separate fix.

The public bodies call their respective `$A` methods. Each `$A` body
calls XR with the exact keyword and a quoted NIL scalar index. Lean
checks both equations on every standard object using the existing
total XR and record repair equations. If X86REC-P rejects the input,
repair supplies an empty entry spine and both readers return T.
An accepted spine with a bad tail can still contain a stored NIL.
The native fixture exercises missing fields, either or both stored
NIL values, invalid field values, wrong order, atoms and bad tails.
[Reader equations][boolean-reader-thms] · [Certified bodies and observations][boolean-reader-fixture]

Each writer's translated wrapper and guard, its XW call, and its
selected `X86-ELEM-FIX` branch are pinned. Both fix branches specialize
to the checked `BOOL-FIX$INLINE` equation. On a logical off-guard write
of integer zero, the fix yields T and the sparse record drops the
default entry for that key. The native fixtures observe that result
through the readers. The scope covers two reader admissions and the
selected fix cases. Both writers remain outside the installation.

The frontier drops exactly the two unary public names, taking 23
bindings to 21. The step and run defining equations and
`X86-RUN-HALTED` hold on the same all-object domain for every
interpretation of the remaining 21 entries. [Frontier theorems][frontier]

### Interrupt-inhibition reader and sparse setter

In the post-#5810 list, the literal call closure of either the
interrupt-inhibition reader or RIP adds just the public and `$A`
wrappers beyond the checked scalar reader closure. The interrupt
reader also reuses the pinned Boolean fix. RIP has a separate signed
integer fix. Either public writer in the same list reaches 17 extra
literal declarations, including the general element-fix dispatch and
its other field cases.

Lean checks `INHIBIT-INTERRUPTS-ONE-INSTRUCTION/1` and its `$A` body against
the existing XR interpretation on every standard object. The scalar
index is the quoted NIL and this field's default is also NIL. A
rejected record repairs to an empty entry spine. A bad tail on an
accepted entry spine still yields the stored T. Native samples also
cover the real Boolean fix. An off-guard write of integer zero stores
T and a write of NIL removes that entry.

The separately exported `X86REC-SET1` receives a key, an already fixed
value and an entry spine. Its Lean equation holds for arbitrary
objects at all three parameters, including atomic tails. It uses the
existing total order and field-default dispatch. Installing the unary
reader reduced the frontier from 21 to 20.
[Setter equation][setter-thms] · [Pinned inhibit reader and setter][inhibit-fixture]

### Interrupt-inhibition writer

The public arity-two wrapper calls its `$A` method, which supplies the
literal interrupt-inhibition keyword and NIL index to XW. The checked
XW and `X86REC-SET` equations preserve that key through the translated
lambda bindings, with `X86-ELEM-FIX-TOP` dispatching on its CAR.
The selected fix branch is the pinned total `BOOL-FIX$INLINE` equation.
`writeA_equation_of_fix` proves that the lifted evaluation only depends
on the fix at this keyword. The installed operation supplies that fix
for every value, including off-guard values.

`X86REC-SET` feeds the fixed value and repaired entry spine into the
checked `X86REC-SET1` recursion. It then returns the original bad part
if the updated spine is empty, or reattaches it to the updated spine.
For a rejected input a NIL write returns the original object. Native
observations include inserting into a malformed record, replacing the
empty entry spine, preserving a bad tail, and removing the default.
The equations range over arbitrary standard objects.
[Writer equations][writer-thms] · [Pinned writer bodies and observations][writer-fixture]

The frontier moves from 20 to 19 by installing exactly the public
writer. The two defining equations and `X86-RUN-HALTED` continue
to hold on the all-object domain. The element-fix cases for other
fields, the other supplied bindings, and raw stobj correspondence
are outside the installed writer slice. [Frontier theorems][frontier]

### Persistent MS writer

The pinned public `!MS/2` calls `!MS$A`, which calls XW with the
literal key `:MS` and NIL scalar index. The first translated
`X86-ELEM-FIX` arm tests EQL against `:MS` and returns the value
formal. The default dispatcher returns NIL. These facts follow from
the certified world bodies. The MS value type accepts any standard
object, so zero, strings and dotted pairs remain as supplied.

Lean lowers both wrappers and proves their equations with the
already-checked XW, record repair, sparse setter and bad-tail
reconstruction. The fix locality proof requires agreement only at
`:MS`, and the selected native arm discharges that case. NIL deletes
the default entry. In a rejected record, writing NIL returns the
original object. Native observations cover malformed records,
preservation of a bad tail, and deletion from a dotted record.

The additional installation removes exactly `X86ISA::!MS/2`,
taking the frontier from 19 to 18. Both defining equations and
`X86-RUN-HALTED` keep the all-object domain. This is the logical
persistent writer; the remaining bindings and raw stobj
correspondence are outside this admission.
[Writer equations][ms-writer-thms] · [Native fixture][ms-writer-fixture]

### Persistent RIP reader

`RIP/1` calls `RIP$A/1`, whose logical body is `XR :RIP NIL X86$A`.
The checked field predicate accepts integers in `[-2^47, 2^47)`.
The reader uses the existing ordered lookup and record repair, with
integer zero as the default. Native and Lean observations cover both
signed endpoints, out-of-range and noninteger entries, and a valid
entry spine with an improper tail that still reads its stored value.

The native `X86-ELEM-FIX` branch for writes is `LOGEXT 48 (IFIX X)`.
The selected fix expands to the low 47 bits combined with the sign
selected by bit 47. The typed equations cover `IFIX`, `LOGEXT`,
and `LOGAPP`, reusing the standard bit operations. The fix sends every
noninteger to zero. Native comparisons cover both signed wrap points,
multiples of `2^48`, and off-guard inputs. The read equation itself
uses record repair and lookup. Only public `X86ISA::RIP/1` is installed,
leaving 17 roots. The step and run equations and `X86-RUN-HALTED` retain
their all-object domain. This slice checks the persistent logical reader
and selected fix, with raw stobj correspondence outside its scope.
[Reader and fix equations][rip-thms] · [Native fixture][rip-fixture]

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
python3 -I tools/acl2-x86isa/check_app_view.py --checkout "$acl2_source" --emit "$work/app-first.json"
python3 -I tools/acl2-x86isa/check_app_view.py --checkout "$acl2_source" --emit "$work/app-second.json"
cmp "$work/app-first.json" "$work/app-second.json"
cmp "$work/app-first.json" corpus/acl2/x86-logical-schema/app-view-8.7.json
python3 -I tools/acl2-x86isa/check_app_view.py
python3 -I tools/acl2-x86isa/check_app_view_reader.py --checkout "$acl2_source" --emit-native "$work/reader-first.json"
python3 -I tools/acl2-x86isa/check_app_view_reader.py --checkout "$acl2_source" --emit-native "$work/reader-second.json"
cmp "$work/reader-first.json" "$work/reader-second.json"
python3 -I tools/acl2-x86isa/check_boolean_readers.py --checkout "$acl2_source" --emit "$work/boolean-first.json"
python3 -I tools/acl2-x86isa/check_boolean_readers.py --checkout "$acl2_source" --emit "$work/boolean-second.json"
cmp "$work/boolean-first.json" "$work/boolean-second.json"
cmp "$work/boolean-first.json" corpus/acl2/x86-logical-schema/boolean-readers-8.7.json
python3 -I tools/acl2-x86isa/check_boolean_readers.py --inhibit --checkout "$acl2_source" --emit "$work/inhibit-first.json"
python3 -I tools/acl2-x86isa/check_boolean_readers.py --inhibit --checkout "$acl2_source" --emit "$work/inhibit-second.json"
cmp "$work/inhibit-first.json" "$work/inhibit-second.json"
cmp "$work/inhibit-first.json" corpus/acl2/x86-logical-schema/inhibit-reader-8.7.json
python3 -I tools/acl2-x86isa/check_inhibit_writer.py --checkout "$acl2_source" --emit "$work/writer-first.json"
python3 -I tools/acl2-x86isa/check_inhibit_writer.py --checkout "$acl2_source" --emit "$work/writer-second.json"
cmp "$work/writer-first.json" "$work/writer-second.json"
cmp "$work/writer-first.json" corpus/acl2/x86-logical-schema/inhibit-writer-8.7.json
python3 -I tools/acl2-x86isa/check_ms_writer.py --checkout "$acl2_source" --emit "$work/ms-writer-first.json"
python3 -I tools/acl2-x86isa/check_ms_writer.py --checkout "$acl2_source" --emit "$work/ms-writer-second.json"
cmp "$work/ms-writer-first.json" "$work/ms-writer-second.json"
cmp "$work/ms-writer-first.json" corpus/acl2/x86-logical-schema/ms-writer-8.7.json
python3 -I tools/acl2-x86isa/check_rip_reader.py --checkout "$acl2_source" --emit "$work/rip-first.json"
python3 -I tools/acl2-x86isa/check_rip_reader.py --checkout "$acl2_source" --emit "$work/rip-second.json"
cmp "$work/rip-first.json" "$work/rip-second.json"
cmp "$work/rip-first.json" corpus/acl2/x86-logical-schema/rip-reader-8.7.json
python3 -I tests/acl2/check_logical_schema.py
lake build --wfail +Silmaril.Logic.ACL2.X86Schema.Tests +Silmaril.Logic.ACL2.Standard.FixedLayout.Tests +Silmaril.Logic.ACL2.X86Run.WithStep.Frontier.Tests
```

The schema SHA-256 is
`33a7676848586fdedbd2ad0891ca73f17ae566fafc4fa47be849e27d45d76258`.
The APP-VIEW fixture SHA-256 is
`76f162514c33940a16ca5ae2247245b5ceb0732940dbb84e227816f9d9e2f1ca`.
The selected-source and mutation checks include field order, type, method
arity, stobj direction, child metadata, and the read/write projection.
The Lean target audits its public declarations and dependencies against
the repository's three-axiom ceiling.

[state]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/x86isa/machine/state.lisp#L662
[generator]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/centaur/defrstobj2/defrstobj.lisp#L1185
[export]: ../../../tools/acl2-x86isa/logical-schema.lisp
[fixture]: ../../../corpus/acl2/x86-logical-schema/acl2-8.7.json
[checker]: ../../../tools/acl2-x86isa/check_logical_schema.py
[records]: acl2-x86-status.md
[slot]: ../../../Silmaril/Logic/ACL2/Standard/FixedLayout/Schema/Defs.lean
[proofs]: ../../../Silmaril/Logic/ACL2/X86Schema/Thms.lean
[booleanp]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/axioms.lisp#L2073
[app-fixture]: ../../../corpus/acl2/x86-logical-schema/app-view-8.7.json
[app-defs]: ../../../Silmaril/Logic/ACL2/X86Schema/AppView/Defs.lean
[app-thms]: ../../../Silmaril/Logic/ACL2/X86Schema/AppView/Thms.lean
[obligations]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/other-events.lisp#L22563
[step]: ../../../Silmaril/Logic/ACL2/X86Step/Source.lean
[frontier]: ../../../Silmaril/Logic/ACL2/X86Run/WithStep/Frontier/Thms.lean
[reader-thms]: ../../../Silmaril/Logic/ACL2/X86Run/Status/AppView/Thms.lean
[reader-export]: ../../../tools/acl2-x86isa/check_app_view_reader.py
[boolean-reader-thms]: ../../../Silmaril/Logic/ACL2/X86Run/Status/BooleanReaders/Thms.lean
[boolean-reader-fixture]: ../../../corpus/acl2/x86-logical-schema/boolean-readers-8.7.json
[setter-thms]: ../../../Silmaril/Logic/ACL2/X86Run/Status/RecordUpdate/Thms.lean
[inhibit-fixture]: ../../../corpus/acl2/x86-logical-schema/inhibit-reader-8.7.json
[writer-thms]: ../../../Silmaril/Logic/ACL2/X86Run/Status/InhibitWriter/Thms.lean
[writer-fixture]: ../../../corpus/acl2/x86-logical-schema/inhibit-writer-8.7.json
[ms-writer-thms]: ../../../Silmaril/Logic/ACL2/X86Run/Status/MsWriter/Thms.lean
[ms-writer-fixture]: ../../../corpus/acl2/x86-logical-schema/ms-writer-8.7.json
[rip-thms]: ../../../Silmaril/Logic/ACL2/X86Run/Status/Rip/Thms.lean
[rip-fixture]: ../../../corpus/acl2/x86-logical-schema/rip-reader-8.7.json
