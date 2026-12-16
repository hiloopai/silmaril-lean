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

## Limits

This projection leaves CU selection, supplementary pairing, indexed string
resolution, split file tables and directive interpretation to the client.
The [pinned errata](errata.md) require split line references to select
`.debug_line.dwo` ([200602.1](https://dwarfstd.org/issues/200602.1.html))
and restrict direct string offsets in split data
([211102.1](https://dwarfstd.org/issues/211102.1.html)).
Recognizing an operand's encoding does not resolve it.

## Reproduce

```sh
make check CHECK_TARGETS="+Silmaril.Dwarf.Macros.Checks"
lake env leanchecker --fresh Silmaril.Dwarf.Macros.Checks
lake env lean -DwarningAsError=true tests/dwarf/Macros/Axioms.lean
lake env bash tests/dwarf/macros.sh
```

The [kernel checks](../../../Silmaril/Dwarf/Macros/Checks.lean) include
malformed schemas, truncation and cross-domain references. The
[compatibility client](../../../examples/dwarf/Macros.lean) compares
GCC's linked output with a four-event source history after dropping
leading line-zero predefined macros. It checks missing imports, a cycle,
an unmatched exit and a wrong directive. The test needs GCC, objcopy and
little-endian ELF. It does not execute the compiled fixture.
