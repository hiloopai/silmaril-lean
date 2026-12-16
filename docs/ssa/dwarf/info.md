# Checking DWARF units and DIE references

Use [Info.Defs](../../../Silmaril/Dwarf/Info/Defs.lean) in an executable and
[Info.Thms](../../../Silmaril/Dwarf/Info/Thms.lean) for the kernel-checked
contracts. Names below are in `Silmaril.Dwarf.Info`. This is an original
object-independent consumer. Its checks concern the structure and internal
links of debugging information. They cannot establish that a compiler
described a source object or machine state truthfully.

## Using the library

1. Supply a `Sections` function for one object. The caller identifies the
   object, maps logical section names to their bytes, applies relocations,
   decompresses sections and chooses the byte order. Use a different object
   number for every separate object. Missing sections have value `none`.
2. Use `decode .standard endian sections objectId .info` for the whole
   `.debug_info` section. Also decode `.types` for DWARF 4 `.debug_types` if
   present. For a standalone DWARF 5 split file select `.dwo` and map the
   suffixed sections to the usual keys. Positions include the initial length
   field in their coordinate system.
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
| Optional extension | `.gnuFlags` additionally accepts v4 GNU all-tail-call-sites and all-call-sites flags, numbers 0x2116 and 0x2117, and v5 GNU pubnames (0x2134). See [LLVM's encoding registry](https://github.com/llvm/llvm-project/blob/llvmorg-19.1.7/llvm/include/llvm/BinaryFormat/Dwarf.def). No other vendor codes. |

Checks apply to the referenced abbreviation table, including unused
declarations. The decoder does not establish that the declared offset is a
table boundary by scanning preceding tables. Reserved codes, v4 legacy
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

The soundness theorem covers decoded structure. A relational proof that each
payload denotes its exact source bytes and a decoder completeness proof remain
open. A caller assembling a catalog manually must establish well-formedness
and consistent object identities. Link checks do not validate target tag,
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

```sh
lake build --wfail +Silmaril.Dwarf.Info.Tests +Silmaril.Wasm.Tools.Dwarf.Info.Checked.Thms
lake env lean -DwarningAsError=true tests/dwarf/InfoAxioms.lean
lake env leanchecker --fresh Silmaril.Dwarf.Info.Tests
lake env leanchecker --fresh Silmaril.Wasm.Tools.Dwarf.Info.Checked.Thms
bash tests/dwarf/info.sh
```
