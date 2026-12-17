# Checking DWARF units and DIE references

Use [Info.Defs](../../../Silmaril/Dwarf/Info/Defs.lean) in an executable and
[Info.Thms](../../../Silmaril/Dwarf/Info/Thms.lean) for the kernel-checked
contracts. Names below are in `Silmaril.Dwarf.Info`. This is an original
object-independent consumer. Its checks concern the structure and internal
links of debugging information. They cannot establish that a compiler
described a source object or machine state truthfully.

For [sibling and reference-role checks](legality.md), use
`Legality.decode` on the complete section set. It also checks
type-unit primary tags and imported-unit roots.

## Using the library

1. Supply a `Sections` function for one object. The caller identifies the
   object, maps logical section names to their bytes, applies relocations,
   decompresses sections and chooses the byte order. Use a different object
   number for every separate object. Missing sections have value `none`.
2. Use `decode .standard endian sections objectId .info` for the whole
   `.debug_info` section. Also decode `.types` for DWARF 4 `.debug_types` if
   present. For a standalone DWARF 5 split file select `.dwo` and map the
   suffixed sections to the usual keys. Positions include the initial length
   field in their coordinate system. Use [whole-section traversal](#whole-section-traversal)
   to check abbreviation boundaries as well.
3. Combine the units in a `Catalog`. Include `decodeSupplement` results for
   the relevant objects if they use `.debug_sup`. Run `cat.checkLinks` after
   decoding all contributions. Read `u.entries` for the preorder list,
   `d.parent` for the parent offset and `d.attribute name` for an attribute.
   For a reference use `cat.resolve u.header.id ref`. The result contains both
   the owning unit and the target DIE. Use `cat.splitPair dwoId` to check a
   skeleton/full-unit pair separately.
4. Keep errors visible. Unsupported codes, missing sections, missing or
   ambiguous evidence, malformed structures and truncated fields have
   explicit error cases. A present empty section decodes to an empty list.
   An empty list of links passes the universal link check.

The [Wasm adapter](../../../Silmaril/Wasm/Tools/Dwarf/Info/Checked/Thms.lean)
checks the existing addr2line section bundle. Empty buffers count as absent
there because the bundle has no presence bits. No addr2line behavior changes.

## Whole-section traversal

For very large units or opaque vendor attribute names, use the
[restartable framing reader](framing.md). It can certify a single record
start from a checked prefix without collecting a DIE tree.

Import [Traversal.Defs](../../../Silmaril/Dwarf/Info/Traversal/Defs.lean)
for executable code and [Traversal.Thms](../../../Silmaril/Dwarf/Info/Traversal/Thms.lean)
for proofs. Use the same sections, object ID, byte order and profile as
above. The result contains the complete tables and units in section order.
Use `idx.units` with the existing catalog and string checkers.

```lean
open Silmaril.Dwarf Silmaril.Dwarf.Info

def entryAt (src : Sections) (n : Nat) : Except Error (UnitId × Die) := do
  let idx ← Traversal.decode .standard .little src 0 .info
  let some (.event owner (.entry d)) := idx.atStart n
    | throw (.missing "non-null DIE start")
  return (owner, d)
```

For many queries, decode once and retain the index. Offsets are absolute
within the selected logical section. A record is a unit header, a non-null
DIE or a null entry that closes a child list. Each `extent` has an inclusive
start and exclusive stop. `idx.atStart` and `idx.tableAt` return `none`
for interior offsets and the section end. A unit can use a shared table or
one out of section order. An offset into a second declaration can look like
a complete table to a reader starting there. The full walk rejects that offset.

The grammar covers [DWARF 4](https://dwarfstd.org/doc/DWARF4.pdf) and
[DWARF 5](https://dwarfstd.org/doc/DWARF5.pdf) §§7.5.1–3, the form
payloads below and the contiguous-table rule in
[DWARF 5 §7.34, issue 230329.1](https://dwarfstd.org/issues/230329.1.html).
It applies to `.debug_info` in either version, v4 `.debug_types`, and
standalone v5 `.debug_info.dwo` with its own `.debug_abbrev.dwo`.
Both sections must be present, even for zero units. Both may be empty.
This strict profile rejects padding, empty tables, duplicate codes
within a table and malformed or unsupported unused tables. Each table
must parse entirely under v5 or v4. If both fail, the scanner reports the
v5 error. Each referring unit also checks the table under its own version.

| Contract under `Traversal` | What follows |
| --- | --- |
| `scan_sound`, `run_unique`, `run_tiling` | The independent `Run` begins at zero, includes every terminated table and ends at the section size. Ordinary specifications exclude zero names and forms. The bytes determine the table list uniquely. |
| `decode_complete` | `Complete` joins that run to a zero-based sequence of well-formed units. Each `Backed` unit has the exact header image and all its events from precisely the declarations of a traversed table. |
| `layout` | Units partition the section. So do the finer header and event spans. [Tables.coverage](../../../Silmaril/Dwarf/Tables/Thms.lean) with `contiguous_iff` gives one covering span per in-bounds byte and none outside. |
| `header_unique`, `complete_unique` | Even without a successful decode premise, two complete interpretations of the same sections agree on the whole index. The v4 root tag settles the compilation versus partial unit distinction. |
| `atStart_exact`, `tableAt_exact` | After success, lookup returns a record or table if and only if some complete byte traversal contains it at that start. No initial target position or target list is assumed. |

These results establish complete coverage and uniqueness on success.
`Run` is a framing grammar. It does not encode every schema restriction
on unused declarations. Theorems do not assert that every grammatical
input is accepted or that the caller supplied an entire physical object.
The scanner reuses the version-specific table readers. The independent
relations share the public schema and form layout with the decoder.

## Exact form payloads

Use [Payload.Thms](../../../Silmaril/Dwarf/Info/Payload/Thms.lean) on its
own or through `Info.Thms`. The [relations](../../../Silmaril/Dwarf/Info/Payload/Defs.lean)
describe the original bounded section bytes. No second decode is needed.

```lean
open Silmaril.Dwarf Silmaril.Dwarf.Info

example (p : Profile) (sections : Sections) (e : Wire.Endian) (us : List DebugUnit)
    (ok : decode p e sections 0 .info = .ok us) (u : DebugUnit) (mem : u ∈ us) :
    ∃ bs, sections .info = some bs ∧ Payload.UnitBytes sections e bs u := by
  obtain ⟨bs, present, exactBytes⟩ := Payload.decode_payloads ok
  exact ⟨bs, present, exactBytes u mem⟩
```

`UnitBytes` describes the abbreviation table at the header's offset in
`.debug_abbrev`, including both kinds of terminator. Each entry or close
event has its exact abbreviation code. A non-null code selects a table
member with matching tag and children flag. Its specifications pair with the
DIE's attributes in order. The end cursor of each field is the start cursor
of the next. The last event reaches the contribution limit.

| Contract under `Payload` | What occupies the bytes |
| --- | --- |
| `value_iff` | Fixed-width values have exact endian-specific digits. Address width and format-dependent offset width are separate. LEB fields retain the actual digit sequence, including padding. Blocks and expressions carry a length followed by the exact slice. Inline strings include the first NUL on the wire. `flag_present` consumes nothing. |
| `actualForm_iff` | Only 0x16 consumes another ULEB selector. The first other form ends the chain. The grammar has no selector-count cap. Each ULEB is subject to Wire's ten-byte and 64-bit limits. |
| `specs_sound`, `directImplicit` | A declared 0x21 has a signed LEB in the abbreviation and consumes zero DIE bytes. |
| `indirectImplicit_iff` | A chain from 0x16 to 0x21 consumes a signed LEB in the DIE after the last selector. No abbreviation constant is available. |
| `readAttribute_iff`, `attributes_iff` | Exact conditions for success at the given start and end cursors, including the version's actual forms. Malformed caller-built specifications with a missing or extraneous implicit constant fail. |

These rules implement DWARF 4 §§7.5.2–4 and DWARF 5 §§7.5.2–5 including
[erratum 221114.1](https://dwarfstd.org/issues/221114.1.html).
`layout` is the numeric form-to-layout table used by both parser and
contract. The lower-level `Read.value` takes an already selected form.
Version checks belong to `Read.readAttribute`. Name and class compatibility
are checked on the complete unit. Blocks, expressions and section indices
require further interpretation. The format proofs make no claim about
agreement with independent program state.

## Strings and independent compiler facts

A `Context` associates the catalog with the same section functions, indexed
by object number, and a common byte order. Run `ctx.checkStrings` to check
all decoded string attributes. `ctx.string u a` returns a list of bytes.
Empty strings and string suffix sharing are valid. Invalid offsets, missing
terminators and incomplete evidence produce errors. Character decoding is
up to the caller.

For a subprogram whose unit and DIE position are known, use
`ctx.validateSignature id (pos - id.start) expected`. The displacement
is relative to the unit header. Construct `expected : Signature` from
independent evidence. For example, a C function returning a signed
four-byte integer and taking one such parameter can be checked as follows.

```lean
def checkTwice (ctx : Context) (obj : Nat) : Except Error Unit := do
  let i32 : Scalar := ⟨4, 5⟩
  let name := "twice".toUTF8.data.toList
  let f ← ctx.subprogram obj name
  let id := f.owner.header.id
  ctx.validateSignature id (f.die.pos - id.start) ⟨name, i32, [i32]⟩
```

The name search is limited to nonvariadic subprograms with `low_pc`
or `ranges` and no declaration or specification attribute. It accepts
direct signatures and one case of an out-of-line instance (§3.3.8).
The concrete subprogram and each parameter must refer to their abstract
counterparts by unit-local offsets, in order and with no name or type
override. The abstract subprogram must carry a nonzero standard inlining
code. Duplicate candidates fail, as does an unreadable candidate name.
`observe` retrieves the same projection without asserting its truth.
Only a successfully obtained, unequal projection yields `.mismatch`.
A missing type does not imply `void`. A lack of parameter children produces
an empty parameter list, which disagrees with any nonempty expected list.

## Coverage and boundaries

The normative targets are [DWARF 5](https://dwarfstd.org/doc/DWARF5.pdf)
with [errata](https://dwarfstd.org/errata-dwarf5.html) and
[DWARF 4](https://dwarfstd.org/doc/DWARF4.pdf).

| Feature | Executable profile |
| --- | --- |
| §§2.1–2.3, 3.1, 7.4–7.5 | V4 full, partial and type units. V5 all six standard unit kinds. Both DWARF formats, both byte orders and [Wire](wire.md) flat address widths and LEB limits. Null entries close child lists. One root, no padding. |
| §7.5.3 | Abbreviation table at the declared offset. Unique codes and attribute names, child flags, paired terminators, repeated indirect selectors and both placements of signed implicit constants ([221114.1](https://dwarfstd.org/issues/221114.1.html)). |
| V4 §7.5.4, v5 §§7.5.4–5 | Standard tag and attribute numbers, class compatibility and actual forms. Blocks, strings and expressions retain bytes. Fixed-width constants retain unsigned bit patterns. `DW_AT_call_origin` has reference class ([171103.1](https://dwarfstd.org/issues/171103.1.html)). |
| V5 §§3.1.2–4, 7.3.2, 7.3.6, 7.5.5 | DWO header IDs, primary TU offsets and signatures, supplementary checksum pairing. Local `ref_addr` domain ([230120.1](https://dwarfstd.org/issues/230120.1.html)). No `ref_addr`, direct string pointers or address base in standalone split units. |
| V5 §§7.5.5, 7.26, 7.34 | Inline, local, line, supplementary and indexed strings. Contiguous tables, version 5, zero padding, whole entries and matching format. Select the exact base, or a single DWO table if its base is absent. No inherited string base ([221203.1](https://dwarfstd.org/issues/221203.1.html)). |
| V4/5 §§3.3, 5.1 | Direct or single-origin subprogram and ordered parameter types, limited to a base type with positive constant byte size and standard encoding. |
| Optional extension | `.gnuFlags` additionally accepts v4 GNU all-tail-call-sites and all-call-sites flags, numbers 0x2116 and 0x2117, and v4/v5 GNU pubnames (0x2134, flag or flag_present). See [LLVM's encoding registry](https://github.com/llvm/llvm-project/blob/llvmorg-19.1.7/llvm/include/llvm/BinaryFormat/Dwarf.def). No other vendor codes in that profile. |
| GNU view attributes | [The opt-in `.gnuViews` profile](gnu-views.md) retains v5 GNU locviews and entry_view with exact forms. For data2, data4 and data8 inline views select [.gnuViewsWide](gnu-views.md#wider-entry-views). Check applicability separately. |

`Info.decode` checks the referenced abbreviation table, including unused
declarations. Only `Traversal.decode` requires a start in the complete
abbreviation section. Reserved codes, v4 legacy
attributes reserved in v5 and unknown extensions are outside the profile.

## What the proofs establish

* `check_iff` and `checkSection_iff` characterize the structural checkers
  exactly. `decode_sound` gives a present section covered contiguously by
  well-formed units. For every member, `Header.Encoded` matches the exact
  original section slice to the independently encoded version-specific
  fields, excluding truncation and reserved lengths. `Forest` specifies the nesting grammar independently.
  `entries_spans` gives bounds and pairwise non-overlap of DIEs.
  `attributeClass_sound` gives membership in both class tables.
* `checkedReference` applies to every reference extracted from an attribute
  of a catalog member after `checkLinks` succeeds. `resolve_iff` characterizes
  success exactly by `Resolved`. This relation requires a
  unique source and unique target unit and DIE. Even duplicate copies count
  as ambiguous. The section-relative theorem allows cross-CU links within
  the same object. Unit-relative links stay in their own contribution.
  Signature references select the primary DIE of a TU in the same object.
* `splitPair_sound` checks unique header identities across different objects.
  `supplementFor_sound` requires compatible roles and matching nonempty
  identifiers. These are comparisons of supplied evidence. The library does
  not compute signatures or checksums, discover files or authenticate them.
* `string_sound` gives `StringValue`. `checkStrings_sound` covers all
  string-valued attributes in the catalog. For an external string, `CStringAt`
  specifies a bounded section slice including the first terminator. For
  an indexed string, `stringOffset_sound` specifies the exact in-bounds
  digits of the offset relative to the selected array. The table selector
  is a premise of this interpretation.
* `validateSignature_sound` establishes `Agrees` at an explicit DIE
  identity. It supplies resolved targets, base-type tags, encoding and
  byte size for the return and every parameter of the selected signature
  source, plus the name's string interpretation. The parameter relation
  preserves order and arity. `validateSignature_unique` excludes conflicting
  successful comparisons at the same DIE identity.

## Open obligations

Acceptance of every conforming section remains open. The byte proofs give witnesses for the actual LEB spelling
and indirect selectors. The normalized IR does not retain those spellings
for lossless serialization. A caller assembling a catalog manually must establish well-formedness
and consistent object identities. The basic `Catalog.checkLinks` does not validate target tag,
sibling semantics, declaration requirements, cycles or attribute applicability
by tag. Type offsets must identify a non-root DIE. The general type graph
and its ABI layout are unchecked.
The signature projection does not compare qualifiers, bit widths, names of
parameters, calling conventions, code ranges, lifetimes or actual values.
Address and list indices, expressions and non-string section pointers are
retained for further interpretation. Package indexes,
GNU split units, general inheritance, cross-object type pools, full file-level split
constraints and validation against program execution remain open.
List searches prioritize small compiler examples and may be quadratic.

## Reproduce

The [kernel examples](../../../Silmaril/Dwarf/Info/Tests.lean) include
cross-unit links, malformed inputs, a big-endian type unit and supplementary
identifiers. The [executable client](../../../examples/dwarf/Info.lean)
uses [fresh linked ELF fixtures](../../../tests/dwarf/info.sh) on little-endian
Linux with GCC, Clang and GNU binutils. It covers v4 and v5 DWARF32 and
DWARF64, GCC type units in both versions and v5 standalone split files from
both compilers. Each compiler also produces optimized v5 two-unit and
standalone split fixtures. The fixture fixes a signed C `int` and checks the width
and arity of `twice` against Clang LLVM IR compiled with `-g0`. LLVM `i32` is
signless. Signedness comes from the C declaration. Every build checks the
expected signature and rejects an intentionally incorrect result size.
No compiler binaries are bundled.

The [traversal vectors](../../../Silmaril/Dwarf/Info/Traversal/Tests.lean)
cover readable interior offsets, shared and unused tables, mixed versions,
missing sections, truncation, a padded null code and wrong domains.
With `--traversal`, the fixture script also runs the
[boundary client](../../../examples/dwarf/Traversal.lean) and
[GNU readelf comparison](../../../tests/dwarf/traversal.py) on each logical
section. The oracle checks ordered table starts, header lengths, table
references and DIE starts and codes including nulls. It infers exclusive
ends from the next start, unit length or section size. Standalone split
files can produce readelf warnings about absent indexed addresses. This
comparison does not resolve those addresses.

The [payload vectors](../../../Silmaril/Dwarf/Info/Payload/Tests.lean)
exercise every standard form number, malformed specifications, short
slices and padded LEBs by kernel reduction. A separate
[readelf comparison](../../../tests/dwarf/payload.py) uses the
[position client](../../../examples/dwarf/Payload.lean) on linked GCC and
Clang v4/v5 DWARF32 and DWARF64 examples. It compares ordered DIE
and attribute positions, abbreviation codes, forms and implicit constants.
The comparison requires a GNU readelf that prints form names under
`--wide` and at least one compiler that emits implicit constants.

```sh
lake build --wfail +Silmaril.Dwarf.Info.GnuViews.Wide.Tests +Silmaril.Dwarf.Info.GnuViews.Tests +Silmaril.Dwarf.Info.Legality.Tests +Silmaril.Dwarf.Info.Packed.Tests +Silmaril.Dwarf.Info.Framing.Tests +Silmaril.Dwarf.Info.Traversal.Tests +Silmaril.Dwarf.Info.Payload.Tests +Silmaril.Dwarf.Info.Tests +Silmaril.Wasm.Tools.Dwarf.Info.Checked.Thms
lake env lean -DwarningAsError=true tests/dwarf/InfoAxioms.lean
lake env leanchecker --fresh Silmaril.Dwarf.Info.Traversal.Tests
lake env leanchecker --fresh Silmaril.Dwarf.Info.Payload.Tests
lake env leanchecker --fresh Silmaril.Dwarf.Info.Tests
lake env leanchecker --fresh Silmaril.Wasm.Tools.Dwarf.Info.Checked.Thms
bash tests/dwarf/info.sh --traversal
python3 -I tests/dwarf/payload.py
node tests/ssa/krishnaswami/check_docs.cjs
```
