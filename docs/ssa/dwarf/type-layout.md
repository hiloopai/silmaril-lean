# Check a compiled object layout against DWARF

Use [Entries.Layout.Defs](../../../Silmaril/Dwarf/Types/Entries/Layout/Defs.lean)
to build a storage graph from a selected closure of debug information entries
(DIEs). Import [Entries.Thms](../../../Silmaril/Dwarf/Types/Entries/Thms.lean)
for the rooted correspondence theorem and the
[layout contracts](../../../Silmaril/Dwarf/Types/Entries/Layout/Thms.lean).
The namespace is `Silmaril.Dwarf.Types.Entries.Layout`.
The [original graph](types.md) and its IDs and selectors are unchanged.
For unordered roots, use [automatic type closure](type-closure.md).
It discovers and schedules dependencies, preserves qualified recursive
referents and checks nominal identities and incomplete declarations.

## Check a root

1. Decode linked sections with [Info](info.md). Supply consistent unit and
   object identities, section bytes and byte order. Select the type DIEs in
   storage dependency order, including any subrange index type before its
   array. Their array positions are the graph IDs. Pointer targets can refer
   forward or back. Supply the target bit origin separately.
2. Use `context info targets origin profile`. This adapter resolves member
   names with `Info.Context.string` and requires valid UTF-8. The default
   Info profile is standard. If supplying a custom `Entries.Context`, the
   name resolver is a caller premise.
3. Supply a `Compiler` independently of those DIEs. At each compiler ID,
   `shapes` gives the original storage observation and `requirements`
   gives the type alignment in bytes and the ordered list of subobject
   requirements. Use an empty list for a non-record. Only a bit field
   lacks an individual byte alignment. Each requirement includes the role
   and effective access. Choose a mapping `key` from DIE IDs to compiler
   IDs and an independently expected compiler ID for the root.
4. Run `verify c src ref key ir expected`. Use the returned `(root, table)`
   for queries such as `project? table.graph.lookup root [.field 1, .field 0]`.
   This example selects the first member of the second subobject.
   Inspect `table.nodes` for role, access and alignment provenance.

`propose` only constructs a candidate. `extract` additionally checks the
units, selected identities, graph and the independent
[storage predicates](../../../Silmaril/Dwarf/Types/Entries/Layout/Model.lean).
`Table.compare` checks graph validity and both compiler observations.
Use `verify` for the combined guarantee. An unsupported entry or unavailable
dependency has an index. Invalid units, inconsistent storage, unresolved
roots, graph errors, missing requirements and wrong requirements fail
separately. A successful extraction alone establishes no compiler agreement.

## Alignment evidence and obligations

[DWARF 5](https://dwarfstd.org/doc/DWARF5.pdf) §2.24 specifies positive byte
alignment. `Alignment.declared n` requires an actual constant on the original
v5 DIE. `Alignment.inferred n` requires absence. A zero, negative, invalid
form or unsupported extension cannot supply a default.
[DWARF 4](https://dwarfstd.org/doc/DWARF4.pdf) has no standard alignment
attribute. This profile does not accept the v5 attribute as a v4 extension.

The extractor proposes byte size for scalar and pointer alignment, target
alignment for modifiers and arrays, and the maximum of one and the slot
requirements for a record. Bit fields contribute their type alignment to
that estimate. A whole subobject defaults to its type alignment. These are
explicit heuristics for ordinary layouts. They can fail even when sizes
and offsets are correct. Both inferred and declared values must equal
the independently supplied requirements exactly.

Every type alignment divides its size. At each ordinary member or base,
the effective requirement divides both the parent alignment and the byte
offset, and is a multiple of the referenced type alignment. If the parent
address is aligned, `Compatible.address` proves that the subobject address
meets both obligations. For example, a four-byte unsigned member with
declared alignment eight at offset sixteen in a sixteen-aligned record
satisfies both. A bit field has no byte address obligation. The checker
rejects an explicit alignment on a bit field.

## Kernel guarantees

* `alignment?_iff` characterizes the evidence in terms of attribute
  presence, edition, class, value and positivity.
* `verify_sound` gives unique root resolution, unit well-formedness,
  `Table.Describes` and `Table.Correct`. `verify_iff` and `Table.compare_iff`
  characterize success given extraction and the compiler facts.
* `Table.Complies.correspondence` relates each record ordinal to a child
  DIE, a renamed compiler span and the exact compiler requirement.
  `Slot.Describes` includes the original type link, versioned placement
  and alignment evidence. `Context.type?_sound` gives Info resolution.
  `Slot.Describes.requirements` connects the natural alignment to the
  compiler's referenced type. `Graph.Correct.project_eq` transports
  every nested selection, including failure, to compiler coordinates.

The predicates share Info decoding and the smaller Entries scalar and
member attribute readers. The record checks use the placement relation
independently of the construction algorithm. Success is relative to the
supplied compiler projection, identity mapping and target conventions.
It does not authenticate compiler inputs, prove a language ABI, establish
an actual object's address or validate all DWARF in an image.

## Supported storage

| Subject | DWARF 4 | DWARF 5 | Accepted observations |
| --- | --- | --- | --- |
| Scalars and modifiers | §§5.1, 5.3 and fig. 15 | §§5.1, 5.3–5.4 | Sized base encodings, pointers, typedef, const, volatile and restrict from Entries. |
| Arrays | §§5.4, 5.11, 7.12 | §§5.5, 5.13, 7.12 | One contiguous dimension, positive constant count or inclusive upper bound, zero lower bound. Any stated byte size must match. |
| Records and bases | §§5.5.1, 5.5.3 | §§5.7.1, 5.7.3 | Sized class, structure or union. A class or structure may contain ordered complete class or structure bases with explicit constant byte offsets and absent or zero virtuality. |
| Data members | §5.5.6 | §5.7.6 | Constant byte or data-bit placement, explicit bit size, and the v4 legacy high-end gap. Class access defaults to private, structure and union access to public. |
| Alignment | Absent | §2.24 | Type and addressable member requirements, including stronger member alignment. |

Omitted array lower bounds require a recognized C or C++ language code.
Both editions accept C89, C, C99 and C++. V5 also accepts C11 and
C++03, C++11 and C++14. A supplied index type must resolve to a selected
signed or unsigned base. Its identity is outside the array projection.
The v5 record passing codes 1, 4 and 5 are allowed as metadata. Passing
semantics, source coordinates, sibling links and type names are outside
the compiler comparison. See the [errata inventory](errata.md), including
the v5 §5.7.10 variant correction.

The profile uses eight-bit bytes, disjoint full-size storage for non-union
subobjects and zero-based union arms. It excludes virtual bases, tail
padding reuse, overlapping empty bases, weakened packing requirements,
methods, variants, enum and prototype extraction, incomplete types,
dynamic offsets, strides and multidimensional subranges. It does not
check source-language bit-field legality or an ABI's choice of padding.
It has no completeness guarantee for other layouts or dependency orders.

## Reproduce

```sh
lake build --wfail +Silmaril.Dwarf.Types.Entries.Layout.Tests
lake env leanchecker --fresh Silmaril.Dwarf.Types.Entries.Layout.Tests
bash docs/ssa/dwarf/type-layout.sh
```

The [kernel examples](../../../Silmaril/Dwarf/Types/Entries/Layout/Tests.lean)
check original encoded DIEs, mutations, divisibility and bound rules.
The [script](type-layout.sh) uses G++, Clang and GNU binutils on
little-endian x86-64 Linux. Override `CXX` and `CLANGXX` for local paths.
The [C++ probe](type-layout.cpp) is compiled without debug information
and linked to the object with strict v4 or v5 debug information. It
measures sizes, alignments, base and member addresses and contiguous
bit ranges from isolated assignments. The [Lean client](../../../examples/dwarf/TypeLayout.lean)
takes role, order, access and array count from the source declarations.
The measurements are executable tests, outside the kernel proof.

For each compiler the natural record passes under both editions.
The over-aligned record passes in v5 with declared alignments 16 and 8.
Under strict v4 the declarations disappear. The inferred values of 4
disagree with the measured requirements and verification must fail.
The client also rejects missing requirements and a base relabeled as
an ordinary field.
