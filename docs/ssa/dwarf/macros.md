# Macro history

[Definitions](../../../Silmaril/Dwarf/Macros/Defs.lean) and
[theorems](../../../Silmaril/Dwarf/Macros/Thms.lean) use
`Silmaril.Dwarf.Macros`. The target is [DWARF 4 and 5](README.md) §6.3.

## Profile

Run `(readSection endian profile strings).run (.ofBytes data)`.
Use `.macinfo lineTable` for DWARF 4. The CU supplies the line table
offset. Use `.dwarf5` for version 5 `.debug_macro`. Its flags select the
offset width and presence of a line table offset. These lists terminate
with zero and have no initial length. Both byte orders are supported.

Both readers accept inline define, undefine, start-file and end-file.
The version 5 reader also accepts define/undefine via `.debug_str`
and imports within the same macro section. Supply the strings from
the same linked object when referenced. Relocate direct string offsets
before parsing. This profile excludes split macro sections, which use
the split line table and disallow direct string offsets (errata
200602.1 and 211102.1). A start-file needs a line table.
Unknown versions, flags and opcodes return errors. GNU version 4 macro
units, vendor extensions, operand tables, indexed strings and
supplementary references are outside the profile. File indexes are
retained with their table offsets. Line-table resolution and token
interpretation are separate obligations.

## Validation

1. Enumerate the whole section so each unit has a known start offset.
2. Call `trace units root budget`. Every event and import costs one
   operation, including the initial reference to the root. A missing
   or ambiguous target fails. Cycles exhaust the budget. Exhaustion
   never produces a successful partial history.
3. Call `validate events expected` with an independently recorded
   preprocessor history for the selected unit.

`trace_iff` characterizes successful expansion for some finite budget
by the inductive `Expands` grammar. This includes repeated imports in
encounter order. `balanced_iff` checks nesting without underflow.
`validate_iff` proves nesting and agreement with the independent log,
including line numbers, raw operands, file identities and order.
These theorems concern the decoded event and import model. The unit
reader, validity of individual directives and full preprocessor
semantics remain open.

## Check

```sh
lake build --wfail +Silmaril.Dwarf.Macros.Thms
lake env leanchecker --fresh Silmaril.Dwarf.Macros.Thms
lake env bash tests/dwarf/macros.sh
```

The [client](../../../examples/dwarf/Macros.lean) compares GCC's linked
output with a four-event source history after dropping leading line-zero
predefined macros. It also checks missing imports, a cycle, an unmatched
exit and a wrong directive. The file test needs little-endian ELF, GCC
and objcopy.
