# Recover a local held in several places

Use [Pieces.Defs](../../../Silmaril/Dwarf/Location/Pieces/Defs.lean)
and [Pieces.Thms](../../../Silmaril/Dwarf/Location/Pieces/Thms.lean),
also exported by the [Location headers](location.md). All names below
are in `Silmaril.Dwarf.Location.Pieces` unless qualified.

## At one PC

1. Set the CU version, address size and resolvers. Use `decode ctx bytes`
   for a standalone local or `readLocal ctx block` for a bounded cursor.
   The resulting `Local` is reusable across snapshots.
2. Call `observe localIR machine frame fuel bits` to obtain all parts.
   An empty piece produces `none` for that piece. An unavailable register,
   missing byte or exhausted instruction budget gives an error.
3. Call `check localIR machine frame fuel expected` for a full comparison.
   Supply the source bit pattern and optional physical layout independently.
   An incomplete object or disagreement gives `.ok false`.
4. For a [packed location list](location-lists.md), call
   `readList ctx sectionCursor ref initialBase` to resolve the reference
   and address ranges once. Call `checkAtPC locals frames scope machine
   base fuel expected` at each PC. This checks all applicable frame
   descriptions before interpreting the active local blocks. A bounded
   empty block masks the default. An unsupported active block is an error.

For example, consider a 128-bit pair whose first 64-bit field is a
register and whose second is a computed value. Use the expected value
`first + 2^64 * second`, where both fields are unsigned bit patterns.
An expected layout of `some [⟨.register 5, 64, 0⟩, ⟨.value, 64, 0⟩]`
also requires the first field to be in register 5. Dropping the layout
checks the bits alone. A recovered `Description` from `describe`
contains snapshot-specific results and must stay with that snapshot.

## What the proofs establish

* `readLocal_spec` records successive instruction reads and piece
  delimiters, subblock bounds and the disassembly of checked programs.
  `Control.no_operand_target` excludes jumps into instruction operands.
  The parser specification uses the released individual opcode readers.
* `recover_iff` and `describe_iff` give execution witnesses for
  computed pieces. Each starts with an empty stack. `suffix_iff`
  characterizes an optional typed load and successive integer conversions
  by width and source signedness.
* `obtains_iff` and `observes_iff` describe source slices by division
  and modulus. They refer to the supplied register map, expression
  semantics and memory loads. `Location.load_spec` identifies the
  observed bytes. `assemble_iff` and `matches_iff` equate reconstruction
  with projecting the independent value onto every piece. A hole cannot
  satisfy that projection. Extra high bits cannot disappear.
* `check_iff` characterizes success on a parsed local. `checkAtPC_sound`
  requires an in-scope PC, matching address sizes, at least one applicable
  frame and local, and truth of every copy. `readList_spec` and
  `list_corresponds` connect the packed list bytes to all reachable states
  for which a compiler client proves the check succeeds.

These claims imply no memory permissions. The client supplies the association
between the object, local, machine snapshot and independent source state.

## Supported combinations

[DWARF 4](https://dwarfstd.org/doc/DWARF4.pdf) and
[DWARF 5](https://dwarfstd.org/doc/DWARF5.pdf) §§2.5 and 2.6.1 cover
expressions and composition. V5 §2.5.1.6 specifies conversions.
The [v5 errata](errata.md) for §2.6.1.2 clarify unavailable pieces.
The entry-value subset still uses an independently supplied entry
register, as described in [Location](location.md).

* Each `DW_OP_piece` or `DW_OP_bit_piece` closes a simple description.
  A local without delimiters is a whole object. The decoder recognizes
  delimiters only after consuming complete operands.
* Each fragment can use the [straight-line integer profile](location.md)
  or a [bounded generic stack program](location-control.md). A program
  may end in an optional v5 `DW_OP_deref_type`, zero or more
  `DW_OP_convert` or `DW_OP_reinterpret` operations, then
  `DW_OP_stack_value`. The prefix supplies the generic word without
  an implicit memory read. Reinterpretation requires equal widths.
* Branches can reach the end of their generic prefix. They cannot
  skip into a typed suffix, another fragment or an operand. Arbitrary
  interleaving of typed and control operations, typed arithmetic,
  floating point, calls, implicit pointers, address spaces and vendor
  opcodes remain outside this profile.
* The profile assumes flat little-endian addresses, low-bit register
  placement and least-significant-bit numbering. Expressions are at
  most 1,024 bytes and objects at most 4,096 bits. Each piece must have
  positive width. Fuel bounds generic instructions **per fragment**.
  It does not bound the number of active list copies. Apply external
  resource limits. List checks leave inactive bytecode uninterpreted.

## Tests

```sh
lake build --wfail +Silmaril.Dwarf.Location.Tests +Silmaril.Dwarf.Location.SectionTests +Silmaril.Wasm.Tools.Dwarf.Location.Thms
lake env leanchecker --fresh Silmaril.Dwarf.Location.Tests
lake env lean -DwarningAsError=true tests/dwarf/LocationAxioms.lean
lake env python3 -B tests/dwarf/pieces_compilers.py
```

The [Lean cases](../../../Silmaril/Dwarf/Location/Pieces/Tests.lean)
exercise both branches, typed suffixes, unavailable pieces, faults,
cross-piece jumps and overlapping copies.
The [compiler test](../../../tests/dwarf/pieces_compilers.py) and
[Lean client](../../../tests/dwarf/PiecesCompiler.lean) require Linux
x86-64, GCC, Clang, binutils, pyelftools and GDB. They use both DWARF
versions, positive and negative inputs, and compare three optimized
pairs at function entry. The symbol supplies the scope. Registers come
from the stripped executable. At entry the CFA is the stack pointer
plus the return-address width. The fixture expects a CFA frame for GCC
and a stack-pointer frame for Clang. The external tools, ABI and CU
type facts are assumptions of these finite tests.
