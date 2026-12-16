# DWARF types and compiler layout

Use [Types.Defs](../../../Silmaril/Dwarf/Types/Defs.lean) to check a resolved
type graph. Import [Types.Thms](../../../Silmaril/Dwarf/Types/Thms.lean) for
the kernel-checked contracts. [The client](../../../examples/dwarf/Types.lean)
constructs a recursive LP64 record and a visitor prototype.

## What success means

1. Assign a dense index to each resolved type entry in the selected graph.
   Keep identity across forward references. Two different units can use the
   same local DIE offset. Resolve aliases, unit links and source-language
   defaults before computing sizes, but retain each supported modifier node.
2. Use `Graph.ofTypes` to infer ranks or provide `Graph.rank` for the table
   yourself. Ranks decrease along members, array elements, enum bases and
   modifiers. Pointer targets and prototype references must resolve but need
   not decrease. `Graph.Valid.wellFounded` justifies recursive layout queries.
   An invalid rank certificate rejects even a graph that admits other ranks.
3. Project the compiler's type and layout facts into `ABI`, independently of
   the debug graph. Supply a proposed mapping `key` to compiler IDs and the
   expected compiler ID of the chosen root. Run
   `g.validate root key abi expected`. The order of errors is missing root,
   wrong root, invalid graph, missing compiler fact, then mismatch.

`Graph.validate_iff` characterizes success by `Graph.Correct`.
`Graph.Valid` checks references and the layout rules below. `Graph.Agrees`
checks the entire observation at **each** mapped ID, including ordered members,
optional member names, spans, scalar encodings, enumerators and prototypes.
`Graph.Correct.follow_eq` preserves the result or failure of every finite
sequence of reference selections from the expected root. There is no depth
limit. The mapping need not be injective and unused compiler entries are
unconstrained. To check only one closure, supply that closed subgraph.

`Graph.ofTypes` preserves the input table. It starts all ranks at zero
and repeatedly computes one plus the largest previous rank among each
node's dependencies, using zero for leaves. It stops at stability or
after one round per node. There is no completeness claim for inference.
A missing dependency cannot pass the separate reference check. The direct
`Graph` constructor defaults to the index as rank for preordered inputs.

The checker establishes correspondence to the supplied observations. It
cannot establish their provenance, complete language or ABI legality, or
what a running machine contains. A structurally consistent layout can still
disagree with the compiler. In the client, moving `next` from byte 8 to
byte 4 preserves `Valid` but fails agreement.

## Select a subobject

After validation, use `project? g.lookup root path` to query a range
relative to the root. An empty path needs a sized root. Select members
by zero-based ordinal with `.field`, contiguous array elements by
zero-based index with `.element`, and modifier targets with `.unmodify`.
Going past a bit field, dereferencing a pointer, selecting the wrong kind
of node or exceeding an index bound fails. In the client,
`[.unmodify, .element 1, .field 1]` selects the five flag bits starting
at bit 131 of a pair of nodes.

`project?_bounds` proves that the selected type has a size and that the
span is in bounds, even without graph validity.
`Graph.Correct.project_eq` proves the same selection in compiler IR
returns the same bit start, width and bit-field marker with the mapped
type ID, or fails on both sides. A range check alone cannot establish
the closure of references, element stride or layout consistency. Run validation
before relying on the result. These are bit coordinates, with no memory
read, address arithmetic or register allocation.

## Static profile

Section numbers refer to the DWARF Committee's
[version 5](https://dwarfstd.org/doc/DWARF5.pdf) and
[version 4](https://dwarfstd.org/doc/DWARF4.pdf). This is an original model
of **normalized observations**. It does not establish tag, form, attribute
or section compliance.

| DWARF 5 | DWARF 4 | Observations and restrictions |
| --- | --- | --- |
| §5.1 | §5.1 | Positive whole-byte base types with the seven encodings in `Encoding`. |
| §§5.3–5.4 | ch. 5, fig. 15 and §5.3 | Sized pointers, typedef, const, volatile and restrict. Modifiers preserve known size or absence of storage. |
| §5.5 | §5.4 | Fixed positive element count, contiguous storage, exact total size. Nest for multiple dimensions. |
| §§5.7, 5.7.6 | §§5.5, 5.5.6 | Struct, class and union storage, explicit incomplete declarations and fixed instance members. |
| §5.9 | §5.7 | Enum with a resolved underlying entry of equal size and an ordered list of names and integer values. |
| §5.10 | §5.8 | Known return type or void, ordered formal types and trailing variadic marker. |

Use `MemberAttrs.normalize? version origin recordBytes typeBytes` on the
decoded, nonnegative constants of an instance member. It accepts only
versions 4 and 5. `MemberAttrs.normalize?_iff` relates the result to
`MemberAttrs.Places`, including the two location alternatives, the
legacy high-end gap and containment. An instance member with neither
location attribute begins at the containing origin. Apply this rule
only after distinguishing an instance member from a declaration or
static member. A present expression, failed read or negative integer
is **never** an absent attribute. Reject duplicates before this step.

For a member, use a record-relative bit start and a positive bit width.
Multiply constant byte offsets by eight. `DW_AT_data_bit_offset` already
counts bits from the containing entity. A whole member occupies its full
type and starts on a byte boundary. Explicit bit size marks a bit field in this C profile. It can be narrower.
The end
must fit within the record. Union arms start at zero and may overlap.
Other records require pairwise disjoint intervals. Padding is permitted.
These are profile restrictions, including for packed or overlapping objects.
A declaration or subroutine can be referenced but cannot supply storage.

For the deprecated DWARF 4 §5.5.6 combination with `DW_AT_bit_offset`,
supply a known unit origin in bytes, unit size in bytes, high-end gap in bits
and field width to `Legacy.start?`. Choose `.low` for low-bit-first
storage or `.high` for high-bit-first storage from the target convention.
`Legacy.start?_iff` proves containment in the unit and the high-end gap
equation. Invalid intervals return `none`. Record containment is checked
separately. DWARF 5 reserves the old attribute code in §7.5.4.

## Boundaries

An absent pointer target or prototype result means **known void**. An absent
member name means anonymous. An unresolved link, unrecognized encoding,
missing size of a complete object or unsupported expression must fail
normalization. Do not turn it into void, an anonymous member, an incomplete
declaration or zero. A declaration is evidence of an incomplete type only.

The model omits type names and alignment, base bit padding, address classes,
endianness overrides, calling conventions, parameter passing, inheritance,
static members, member functions and variants. It does not check enum value
ranges, scalar representation or which member types a language allows as
bit fields. Unspecified and dynamic types, strides, bounds, flexible arrays,
coarrays, templates, conditions and the remaining type families are outside
the profile. The [DWARF 5 errata](https://dwarfstd.org/errata-dwarf5.html)
clarification for §5.7.10 concerns tagless variants, which remain unsupported.

A prototype is distinct from a type unit's eight-byte signature.
This layer does not compute or resolve signatures (v5 §§7.5.1.3, 7.32,
v4 §§7.5.1.2, 7.27), parse DIEs or evaluate member location expressions.
No vendor extensions are assumed.

## Reproduce

```sh
lake build --wfail +Silmaril.Dwarf.Types.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true --run examples/dwarf/Types.lean
lake env leanchecker --fresh Silmaril.Dwarf.Types.Thms
```

The independent [C probe](../../../tests/dwarf/types.c) checks sizes and
pointer position at compile time and all 256 bit-field values at runtime
on little-endian x86-64 LP64. Inspect the producer's attributes separately.

```sh
set -eu
d=$(mktemp -d)
for cc in gcc clang; do
  for v in 4 5; do
    "$cc" -Wall -Wextra -Werror -O0 -gdwarf-"$v" tests/dwarf/types.c -o "$d/node"
    "$d/node"
    readelf --debug-dump=info "$d/node"
  done
done
```

GCC 14 with DWARF 4 used high-end gaps 29 and 24 in a four-byte unit.
GCC 14 with DWARF 5 and Clang 23 with either version used data bit
offsets 0 and 3. The client checks the corresponding constants by kernel
reduction. The probe and these observations are specific to the example.
