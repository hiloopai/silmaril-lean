# Macro units and preprocessing history

Use [Macros.Defs](../../../Silmaril/Dwarf/Macros/Defs.lean) for execution
and [Macros.Thms](../../../Silmaril/Dwarf/Macros/Thms.lean) for contracts.
Both use the namespace `Silmaril.Dwarf.Macros`.

## Byte grammar

`scanSection endian profile bytes` returns every unit with its start,
exclusive end, header, schema and records. Choose `.macinfo lineOffset`
for a DWARF 4 list using the CU's line table, or `.dwarf5` for a DWARF 5
macro section. Neither format has an initial length. Opcode zero terminates
a unit. A partial final unit rejects the section.

| Standard | Reader profile |
| --- | --- |
| [DWARF 4](https://dwarfstd.org/doc/DWARF4.pdf) §§6.3, 7.22 | Headerless lists, inline define and undefine, start/end file, opaque vendor extension 255. |
| [DWARF 5](https://dwarfstd.org/doc/DWARF5.pdf) §§6.3.1, 7.23 | Version 5 header, both byte orders, four- or eight-byte offsets, optional line offset and opcode declarations. |
| V5 §§6.3.2–3 | All 12 standard opcodes. Inline, local, indexed and supplementary strings and both import domains remain distinct. A start-file requires a line offset. |
| V5 §6.3.1 | Vendor codes 224–255 require a declaration. All listed operand forms are consumed, including length-prefixed blocks, signed and unsigned LEBs, data16, three-byte indices and format-sized offsets. Values are opaque. |

Reserved flags, unsupported forms, duplicate declarations and descriptions
of standard codes that disagree with their form vectors fail. The
[Wire bounds](wire.md) apply to integers, 64-bit LEBs and NUL-terminated
strings. GNU version 4 `.debug_macro` is a different profile and is rejected.

`Rule.Matches` describes positions, radix digits, LEB byte sequences,
terminated strings and exact slices. `Series` describes repetition through
a terminal record. Neither relation calls a reader. `Rule.read_iff`
establishes soundness and completeness, including the progress bound for
repetition. `scanSection_iff` specializes this to the whole section with
its literal end position. The [syntax](../../../Silmaril/Dwarf/Macros/Encoding.lean)
is shared by the two interpretations. The theorem establishes byte
decoding for this profile. It does not assert directive or source truth.

## Check a compilation

The [history API](../../../Silmaril/Dwarf/Macros/History.lean) takes
relocated sections and an independent preprocessor script.

1. Call `openObjects image cuStart split other`. For an ordinary CU,
   [Line](line.md) selects the statement list, name and compilation directory.
   [Info](info.md) supplies the DIE attributes. The macro pointer must be
   a section offset at a unique unit start, from `DW_AT_macro_info` in v4
   or `DW_AT_macros` in v5.
2. Provide `Line.Inputs` from the compilation. Each used file number maps
   to a compiler source ID and actual input bytes. Several numbers may name
   the same read. The primary entry and every entered file must match the
   resolved path and available metadata. The first file is 1 in the v4
   profile and 0 in v5. An alias of the primary can open the main file.
3. Call `checkHistory context inputs budget script`. On success,
   `state.lookup name` gives the surviving definition. For inspection,
   `history context inputs budget` returns the expanded events before
   directive validation. It does not certify nesting or the primary input.

Every visited record, including an import, costs one budget unit.
An import substitutes the target's records at that point, retaining its
object and line offset. The root is already selected and costs nothing.
An interior offset, missing reference, extension of unknown meaning or
exhausted budget never returns a partial history. The complete sections
must parse, but only reachable records need to resolve.

### String and file domains

| Domain | Resolution |
| --- | --- |
| Ordinary CU | Inline text, local `.debug_str`, CU-based `.debug_str_offsets`, and paired supplementary strings. A start-file requires the CU's statement-list offset. |
| Standalone v5 DWO | Supply only suffixed sections under their neutral IDs. The split CU's root macro header selects a boundary in `.debug_line.dwo`. Indexed strings use the DWO's own offsets table. Direct string offsets and supplementary references are rejected. |
| Supplementary object | Supply `some image` for `other`. Both `.debug_sup` descriptors must pair through Info. Imported local string offsets and local imports remain in that object. A strings-only peer needs no macro section. |

The [pinned errata](errata.md) clarify the split line-table reference
([200602.1](https://dwarfstd.org/issues/200602.1.html)) and prohibit
direct string offsets in split data
([211102.1](https://dwarfstd.org/issues/211102.1.html)).
The split profile requires a root line offset, CU name and directory.
It does not join skeletons or index DWP packages. The peer profile
rejects start-file records, indexed strings needing a peer CU, and
further supplementary references. Pairing compares descriptor roles
and identifiers. It does not find files or authenticate their contents.

### Directive semantics and proof obligations

[Directives](../../../Silmaril/Dwarf/Macros/Directives.lean) models
DWARF 4 §6.3 and DWARF 5 §§6.3.2–3. Line-zero options precede one
main-file inclusion. A nested inclusion names its parent's source ID
and a positive line. Each exit must close the current file. Definitions
and removals change one shared environment, including across exits.
`Directives.lookup_lastWrite` characterizes the final binding for any
name. Identifiers and distinct parameters use ASCII C spelling, with
an optional final ellipsis. Replacement text is opaque. The model
does not tokenize C, select conditional branches, expand macros or
derive a preprocessing script from source text.

* `openObjects_sound` proves CU and macro selection, section grammar
  and pairing. `text_sound` establishes operand provenance.
* `history_sound` proves ordered substitution by `Derives`, which
  uses neither a budget nor the reader's work list.
* `Directives.check_iff` characterizes exact spelling and execution
  of a script by `Models`. The default uses the standard separator
  even for an empty definition. `.clangEmpty` omits that separator
  only for empty replacements. Both modes enforce option order.
* `checkHistory_sound` proves `Correct` given successful object and
  script checks, `Line.Witnessed` for that compilation and evidence
  that `run.actions script` holds. The caller must model the actual
  compiler reads and directives independently. A plausible inventory,
  matching checksum or script extracted from the macro section cannot
  supply those proofs.

## Direct-string compatibility API

Run `(readSection endian profile strings).run (.ofBytes data)` for
inline and relocated local strings, file entries and local imports.
This projection rejects vendor records, empty text and references requiring
more context. The lower-level scanner retains those records.

1. Enumerate the whole section so that each import names a unit start.
2. Call `trace units root budget`. Every event and import costs one
   operation, including the initial reference to the root. Missing or
   ambiguous targets fail. Cycles exhaust the budget. A failure never
   returns a partial history.
3. Call `validate events expected` with an independently recorded
   preprocessor history for the selected unit.

`trace_iff` characterizes successful expansion for some finite budget
by `Expands`. Repeated imports repeat their effects in encounter order.
`balanced_iff` checks nesting without underflow. `validate_iff` proves
nesting and agreement with the supplied log, including lines, raw
operands, file indices and event order.

## Reproduce

```sh
make check CHECK_TARGETS="+Silmaril.Dwarf.Macros.Checks"
lake env leanchecker --fresh Silmaril.Dwarf.Macros.Checks
lake env lean -DwarningAsError=true tests/dwarf/Macros/Axioms.lean
lake env bash tests/dwarf/macros.sh
lake env bash tests/dwarf/Macros/history.sh
```

The [kernel checks](../../../Silmaril/Dwarf/Macros/Checks.lean) include
malformed schemas, truncation and cross-domain references. The
[compatibility client](../../../examples/dwarf/Macros.lean) compares
GCC's linked output with a four-event source history after dropping
leading line-zero predefined macros. It checks missing imports, a cycle,
an unmatched exit and a wrong directive. The test needs GCC, objcopy and
little-endian ELF. It does not execute the compiled fixture.

The [two-object proof](../../../Silmaril/Dwarf/Macros/HistoryChecks.lean)
instantiates the full contract, exercises imports inside the peer and
shows how a same-size substitution can pass an inventory check yet
lack an independent witness.

The [history client](../../../examples/dwarf/Macros/History.lean) and
[test driver](../../../tests/dwarf/Macros/history.sh) use two original
C inputs and a separate `-E -dD` invocation for the predefined macros.
They require GCC, Clang, objdump and objcopy on little-endian ELF.
GCC 14.2 passes the strict check in v4, v5 and standalone v5 DWO.
Clang 19.1 emits line-zero definitions after the main file and omits
the separator for an empty definition. The client checks the entire
observed order, asserts strict rejection, then moves the checked suffix
before the source actions and checks the environment with `.clangEmpty`.
This producer-specific test does not certify the original order as
standard. These runs test executable comparisons, without proving the
external compilers or executing their output.
