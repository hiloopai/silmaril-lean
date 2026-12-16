# DWARF types and compiler layout

Use [Types.Defs](../../../Silmaril/Dwarf/Types/Defs.lean) to check a resolved
type graph. Import [Types.Thms](../../../Silmaril/Dwarf/Types/Thms.lean) for
the kernel-checked contracts. [The client](../../../examples/dwarf/Types.lean)
constructs a recursive LP64 record and a visitor prototype.
The [entry checker](#check-decoded-type-entries) connects a narrower profile
to Info and Location. Its client runs on real linked images.
For sized C and C++ objects, the [static layout extractor](type-layout.md)
builds the graph from DIEs and checks alignment, nonvirtual bases, access,
bit fields and fixed arrays against independent compiler facts.
For unordered roots, use [automatic type closure](type-closure.md).
It discovers and schedules dependencies, preserves qualified recursive
referents and checks nominal identities and incomplete declarations.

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

The core graph omits type names and alignment, base bit padding, address classes,
endianness overrides, calling conventions, parameter passing, inheritance,
static members, member functions and variants. It does not check enum value
ranges, scalar representation or which member types a language allows as
bit fields. Unspecified and dynamic types, strides, bounds, flexible arrays,
coarrays, templates, conditions and the remaining type families are outside
the profile. The [DWARF 5 errata](https://dwarfstd.org/errata-dwarf5.html)
clarification for §5.7.10 concerns tagless variants, which remain unsupported.

A prototype is distinct from a type unit's eight-byte signature.
The separate [type-signature checker](type-signatures.md) recomputes
static type signatures and validates one-hop declaration links.
The core graph does not compute or resolve signatures (v5 §§7.5.1.3, 7.32,
v4 §§7.5.1.2, 7.27), parse DIEs or evaluate member location expressions.
No vendor extensions are assumed.

## Reproduce

```sh
lake build --wfail +Silmaril.Dwarf.Types.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true --run examples/dwarf/Types.lean
lake env leanchecker --fresh Silmaril.Dwarf.Types.Thms
```

The independent [C probe](types.c) checks sizes and
pointer position at compile time and all 256 bit-field values at runtime
on little-endian x86-64 LP64. Inspect the producer's attributes separately.

```sh
set -eu
d=$(mktemp -d)
for cc in gcc clang; do
  for v in 4 5; do
    "$cc" -Wall -Wextra -Werror -O0 -gdwarf-"$v" docs/ssa/dwarf/types.c -o "$d/node"
    "$d/node"
    readelf --debug-dump=info "$d/node"
  done
done
```

GCC 14 with DWARF 4 used high-end gaps 29 and 24 in a four-byte unit.
GCC 14 with DWARF 5 and Clang 23 with either version used data bit
offsets 0 and 3. The client checks the corresponding constants by kernel
reduction. The probe and these observations are specific to the example.

## Check decoded type entries

Import [Entries.Defs](../../../Silmaril/Dwarf/Types/Entries/Defs.lean) for
the executable and [Entries.Thms](../../../Silmaril/Dwarf/Types/Entries/Thms.lean)
for the contracts. Names are in `Silmaril.Dwarf.Types.Entries`.

1. Decode the chosen object's sections with [Info](info.md). Run
   `Catalog.checkLinks` for a catalog-wide link check. Identify the
   intended source DIE and take its unit ID and actual type reference.
2. Bind each proposed graph index to an `Info.Target` in `Context.targets`.
   Keep the original catalog. Supply the bit-counting convention and a
   name resolver. A present but unresolved member name fails. Names of
   types themselves and source coordinates are outside the observation.
3. Call `c.verify src ref g key abi expected`. The proposed graph supplies
   dependency sizes. All entries must reproduce the proposed shapes and
   pass the rank, layout and compiler checks. This permits forward and
   recursive links without recursively expanding DIEs. It is safe to
   propose sizes from IR because the checker also checks the debug
   interpretation of every dependency.

`Context.verify_sound` gives structural well-formedness of the supplied
units, Info's independent `Resolved` condition for the root, unique bound
identities, per-entry reproduction and `Graph.Correct`. The checker
compares every proposed shape to `Context.shape?`. For a record,
`Context.Reproduces.record_member` recovers a child at the same ordinal,
its type ID, extracted attributes, storage size and `MemberAttrs.Places`.
`Context.type?_sound` traces the ID to the actual reference and its unique
destination. Invalid units, unbound roots, unsupported or inconsistent
entries and graph errors are distinct from success. The checks are
intended for small closed graphs. They compare complete targets and
scan candidate tables and unit entries repeatedly.

### Entry coverage

The bridge accepts whole-byte base types, plain pointers, the four
modifiers, and sized structures, classes and unions with fixed instance
members. See the chapter 5 table above. In this flat C profile a pointer
without a byte size uses the unit address size, and an absent pointee
means void. Fixed-width constants use Info's unsigned interpretation.
Nonnegative signed constants are also accepted. Only the listed layout
attributes, names, sibling references and declaration coordinates are
allowed. In particular an expression, specification link, declaration
flag, external member or unknown child cannot silently become a
zero-offset field. Arrays, enums, prototypes and incomplete declarations
are available only in the core graph.

[Info](info.md) resolves unit, section, supplementary and signature
references. In v4 a signature can select a primary type in
`.debug_types` (§7.5.1.2), in v5 in `.debug_info` (§7.5.1.3).
The bridge accepts direct `DW_FORM_ref_sig8` links through that resolver.
It does not redirect `DW_AT_signature` stubs, recompute the signature
(v4 §7.27, v5 §7.32), authenticate the object or validate the caller's
selection of a variable. The structural theorem starts at the decoded
catalog. Info's byte-decoding and link limitations still apply. The
string resolver is an input. No new byte reader is defined by Types.

### Field truth at a snapshot

For a whole object in memory, construct a `FieldQuery` with the selector
path, a [Location](location.md) expression for the object's address, and
independent expectations for the address, selected compiler type ID and
unsigned bit pattern. Run `c.verifyField` with the same type arguments,
the query, machine snapshot and optional frame base.

`Context.verifyField_sound` gives the checked type correspondence and
`FieldQuery.TrueAt` expressed in **compiler** coordinates. Location must
report exactly the expected memory slice and bits. A missing input or
unsupported selection gives an error. An observed discrepancy gives
`.ok false`. Only `.ok true` establishes correspondence.

This uses the low-bit-first little-endian memory profile of Location
(v5 §§2.5–2.6, v4 §§2.5–2.6) and its width and address guards. The
caller supplies the object expression. This does not extract a local
variable's location from its DIE, select a PC range, decode a signed or
floating value, or support split or register-resident objects.

### Linked image test

The [kernel tests](../../../Silmaril/Dwarf/Types/Entries/Tests.lean)
start with a synthetic type unit and mutate its field offset.
[The executable](../../../examples/dwarf/TypeEntries.lean) takes section
files from a linked image. It resolves the local `v` and checks its
recursive record against independently numbered IR facts from the C
probe. Its fixture-only name resolver uses the existing Wire and Info
readers for inline strings, `strp` and Clang's single DWARF32 `strx1`
table. It assumes that table has its base at byte 8.
The address and memory in the second part are a **synthetic snapshot**.
The executable checks rejection of a wrong layout, a lost name, equal
bits at a wrong address, missing frame data and an ambiguous signature.

```sh
lake build --wfail +Silmaril.Dwarf.Types.Entries.Tests
lake env leanchecker --fresh Silmaril.Dwarf.Types.Entries.Tests
```

Run this Bash block with GCC, Clang and GNU binutils on little-endian
x86-64 Linux. The optional `.gnuFlags` Info profile admits producer
flags. It does not enable other extensions in the layout interpretation.

```bash
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
root=$(mktemp -d)
trap 'rm -rf "$root"' EXIT
lake build --wfail +Silmaril.Dwarf.Types.Entries.Thms
for v in 4 5; do
  for producer in gcc clang gcc-tu; do
    flags=()
    cc="$producer"
    if [[ "$producer" == gcc-tu ]]; then
      cc=gcc
      flags=(-fdebug-types-section)
    fi
    dir="$root/$producer$v"
    mkdir "$dir"
    "$cc" -Wall -Wextra -Werror -O0 -gdwarf-"$v" "${flags[@]}" -c docs/ssa/dwarf/types.c -o "$dir/node.o"
    gcc "$dir/node.o" -o "$dir/node"
    "$dir/node"
    for s in info abbrev str line_str str_offsets types; do
      if objdump -h "$dir/node" | grep -F " .debug_$s " >/dev/null; then
        objcopy --dump-section ".debug_$s=$dir/$s" "$dir/node" "$dir/copy"
      fi
    done
    lake env lean -DautoImplicit=false -DwarningAsError=true --run examples/dwarf/TypeEntries.lean \
      "$dir" "$producer" "$v"
  done
done
```
