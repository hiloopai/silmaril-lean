# DWARF line tables

Import [Line.Defs](../../../Silmaril/Dwarf/Line/Defs.lean) for the reader,
machine and queries, or [Line.Thms](../../../Silmaril/Dwarf/Line/Thms.lean)
for their contracts. All names below belong to `Silmaril.Dwarf.Line`.

## From bytes or compiler IR to a matrix

1. Supply a `Context` for one linked image. Provide its byte order and
   relocated sections. For v4 also supply the CU address size and compilation
   directory. Use `decodeAt ctx stmtList` at the CU's `DW_AT_stmt_list` offset.
   To iterate contributions, use `decode ctx cursor` and pass its returned
   cursor to the next call. Neither call assumes a particular object format.
2. A successful `Table` retains the DWARF format, header, instruction list
   and matrix. A compiler with its own line IR can call `run header ops`
   directly. The matrix carries the final file table, including v4 additions.
3. Query `table.lookup pc` with an address and operation index. An
   unrepresentable pointer gives `none`. A gap gives `some []`. Otherwise
   each span has a row and an exclusive limit. `row.source = none` means
   the producer explicitly assigned line zero.
4. Use `events table.matrix.entries pc` for every ordinary row **at** a PC.
   Breakpoint, basic-block, prologue and epilogue flags refer to that point.
   They do not mark every operation in the interval.

An error rejects the whole contribution. `Error` distinguishes unsupported
features, malformed records, Wire failures and machine faults. The
[Wasm adapter](../../../Silmaril/Wasm/Tools/Dwarf/Line/Checked/Thms.lean)
accepts the existing string sections through `StrSecs.lineContext`.
`LRow.ofChecked` is a lossy projection. The legacy addr2line path keeps
its own error, tombstone and coincidence policies.

## Operation advance

For a non-special `advancePC n`, add `n` to the operation index. Divide
by `maxOps` to count whole instructions and multiply that quotient by
`minLength` to get the byte advance. The remainder is the new operation
index. For example, with three slots per four-byte instruction, advancing
two slots from `(16, 2)` reaches `(20, 1)`. On a single-slot machine,
`PC.advance_scalar` gives the usual scaled byte advance.

A special opcode subtracts `opcodeBase` and divides the result by
`lineRange`. The quotient is the operation advance. The remainder plus
the signed `lineBase` is the line delta. The machine emits the resulting
row. Copy and special opcodes then clear the discriminator, basic-block,
prologue-end and epilogue-begin registers. Fixed advance adds **bytes**
and resets the slot to zero. Set-address also resets the slot. End-sequence
resets all registers while keeping the accumulated file table.

## What the proofs establish

* `decode_iff` characterizes success and the exact suffix by `Encodes`.
  `decodeAt_iff` adds section selection. The grammar sequences field relations
  through intermediate cursors and requires exact exhaustion of each header
  and extended instruction. Fixed integers use Wire's radix-digit relation
  and slices use its partition relation. Other leaves use their reader
  semantics, including LEBs, address and path references, NUL scanning and
  contribution framing. The instruction relation `Program` requires progress
  through the entire slice. `program_iff` shows the decoder's iteration bound
  loses no such programs. `Fields.path_iff` characterizes NUL scanning
  by a sequence of nonzero byte fields followed by the first zero byte.
* `run_iff` characterizes successful IR evaluation by `Produces`, using
  single-step register semantics. `produces_ordered` rules out backwards
  intervals. `produces_closed` guarantees that every nonempty output ends
  in a marker. Neither theorem orders different sequences by address.
* `mem_lookup` characterizes every hit by two consecutive entries in the
  original matrix and a lexicographic half-open interval. A stop excludes
  every slot at its address and starts no interval. For coincident rows,
  earlier intervals are empty. `mem_events` still finds all those rows.
  Sequences can overlap, have gaps or start at lower addresses. Source
  lines can decrease, and different ranges can have identical origins.

These are refinement results for the stated profile. They do not establish
that a producer associated the right source with a machine instruction.

## Checking a compiler's source evidence

Supply PCs from an independent instruction layout and expected sources from
the compiler's origin records. Include gaps if they matter. For example, a
function can require two origins at a shared operation, one origin in each
of several disjoint ranges and no attribution beyond its last instruction.
The [kernel-checked client](../../../Silmaril/Dwarf/Line/Checks.lean)
constructs such a reference independently and rejects omissions and additions.

* `CorrectOn entries domain origin` requires the matrix and the supplied
  relation to agree in both directions for every PC in the domain. An origin
  includes file identity, line, column and discriminator.
* `table.validate pcs expected` checks pointer bounds and compares sets at
  each PC. Use `[]` for no covering row and `[none]` for line zero.
  `checked_iff` combines this test with decoding. For IR, use
  `validate matrix.entries pcs expected` and `correctOn_of_validate`.
  The latter requires evidence that the PC list covers the domain and
  that the reference lists represent the independent relation.
* Source sets intentionally ignore order and duplication. For exact ordered
  point rows, including flags and ISA, use `validateEvents` and
  `validateEvents_iff`. Evidence for one observation need not certify the other.

A finite check says nothing about omitted PCs. An empty domain checks
nothing. Neither a successful parse nor a comparison with a second DWARF
reader establishes compiler provenance. Queries scan the matrix. Validation
builds the spans once and scans them for each supplied PC.

## Standards and profile

The model follows [DWARF 5](https://dwarfstd.org/doc/DWARF5.pdf),
[its errata](https://dwarfstd.org/errata-dwarf5.html) and
[DWARF 4](https://dwarfstd.org/doc/DWARF4.pdf). Versions refer to the line
header. Both support DWARF32 and DWARF64 and either byte order.

| Sections | Implemented behavior |
| --- | --- |
| §§6.2.1–6.2.3 | All line registers, initial file 1 in both versions, end markers retaining only the meaningful address. |
| §6.2.4, v4 | NUL-terminated directory and file lists, implicit directory zero, files numbered from one, timestamps and sizes. |
| §§6.2.4–6.2.4.1, v5 | Counted tables with unique content codes. Directories and files start at zero. Paths use `string`, `strp`, `line_strp` or `strp_sup`. File fields support directory index, timestamp including block, size and 16-byte MD5 with the standard numeric forms. |
| §§6.2.5.1–6.2.5.3, v4 §7.21, v5 §7.22 | Special opcodes and standard opcodes 1–12 below the header's base. Extended end sequence, set address, set discriminator, and v4 define file. Nonzero default statement bytes mean true. |
| §§7.2, 7.4, 7.6 | [Wire](wire.md) contribution lengths, bounded fields and 64-bit LEB profile. Flat addresses of 1, 2, 4 or 8 bytes. |

In v5, §6.2.4 numbers the files from zero while Table 6.4 initializes
the register to one. Producers can explicitly select zero. This reader
never substitutes file zero when file one is missing.

Supply `Context.supplementaryStrings` from the supplementary object’s
`.debug_str` for `DW_FORM_strp_sup`. Object selection and identity checks
remain the caller’s responsibility.

Following errata [240320.2](https://dwarfstd.org/issues/240320.2.html)
and [200505.6](https://dwarfstd.org/issues/200505.6.html), the matrix keeps
point flags and discriminators even at repeated source positions.
[180914.1](https://dwarfstd.org/issues/180914.1.html) concerns the v5 count.
For [210628.1](https://dwarfstd.org/issues/210628.1.html), `FileKey` preserves
the compilation directory, subordinate directory and name as bytes. Interpret
a relative v5 compilation directory relative to the linked image, a relative
subdirectory against the compilation directory and an absolute path on its own.
Key comparison is structural. No path normalization, file access, source
checksum verification or CU name matching is performed.

### Limits

* The profile rejects segmented addressing, indexed split
  strings, directory metadata beyond the path, vendor content (§6.2.4.2),
  unknown instructions and v5's deprecated define-file instruction. It
  does not silently skip these or claim a partial matrix.
* Header and extended lengths must match exactly. File names must be
  nonempty and directory indices in range, even for absolute names. File
  indices are resolved at row emission. Duplicate schema fields, unexpected
  standard operand counts, line underflow, address overflow, backwards
  operation moves within a sequence and unfinished sequences are errors.
* An IR program need not have a byte encoding. `run` checks machine
  parameters and effects. The byte grammar adds encoding constraints.
  No ELF loading, relocation application, DIE linkage, inline call chains,
  split-unit selection, tombstone policy or executable-instruction discovery
  is implied. There is no equivalence claim for the legacy Wasm reader.

## Reproduce

From the repository root with the pinned toolchain, run

```sh
make check CHECK_TARGETS="+Silmaril.Dwarf.Line.Checks +Silmaril.Wasm.Tools.Dwarf.Line.Checked.Thms"
lake env leanchecker --fresh Silmaril.Dwarf.Line.Checks
lake env leanchecker --fresh Silmaril.Wasm.Tools.Dwarf.Line.Checked.Thms
lake env lean -DwarningAsError=true tests/dwarf/LineAxioms.lean
lake env python3 tests/dwarf/line_oracle.py
```

The optional [oracle](../../../tests/dwarf/line_oracle.py) needs GCC, Clang,
objcopy and llvm-dwarfdump with an OpIndex column. Set `DWARFDUMP` to
select a versioned binary. It compiles a small linked x86-64 fixture at
`-O0` and `-O2` in each version, runs the
[section client](../../../examples/dwarf/Line.lean), and compares every
ordinary row register and end address with LLVM. The client takes three raw
section files and accepts a single little-endian contribution. The compiler
comparisons are executable tests. The theorems in `Line.Checks` use kernel reduction.
