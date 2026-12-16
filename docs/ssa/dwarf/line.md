# DWARF line tables

Import [Line.Defs](../../../Silmaril/Dwarf/Line/Defs.lean) for the reader,
machine and queries, or [Line.Thms](../../../Silmaril/Dwarf/Line/Thms.lean)
for their contracts. The namespace is `Silmaril.Dwarf.Line`. For source
identity start with [CU and file validation](#cu-and-file-validation).
For concrete declarations, calls and operation lookup by compiler input
ID see [DIE and PC attribution](#die-and-pc-attribution).
For a standalone split object see [File metadata and split strings](#file-metadata-and-split-strings).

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

## CU and file validation

`openUnit image start` takes the **CU header offset** in a relocated
ordinary object's `.debug_info`. It selects the CU, reads its root
`DW_AT_name`, `DW_AT_comp_dir` and `DW_AT_stmt_list`, finds the latter
in the complete framing of `.debug_line`, and decodes that slice.
`Image.profile` defaults to `.standard`. Choose `.gnuFlags` for the
specific extensions listed in [Info](info.md).

`openUnit_sound` proves `Linked`. `OwnsUnit` gives complete CU coverage,
header bytes, DIE payloads, abbreviation bytes and unique selection.
`RootString` uses the Info string contract. `PointsTo` requires a real
[contribution boundary](tables.md) and exact exhaustion. The line and CU
address sizes, offset formats and compilation directory spellings must
agree. CU and line versions may differ. The API accepts ordinary compile
units with an explicit name, directory and section-offset statement list.
It has no supplementary object or skeleton fallback.

To establish file identity use [the compiler interface](../../../Silmaril/Dwarf/Line/Identity.lean).

1. Capture the linked image's absolute parent directory, the compilation
   working directory and the primary source ID in an `Invocation`.
   `Inputs.assigned` maps DWARF file numbers to compiler source IDs.
   `Inputs.opened` maps those IDs to the source path, bytes and optional
   modification time read **during this compilation**.
2. Call `checkUnit image start inputs`. It checks the primary name and
   working directory, every numbered file in the final table, and every
   ordinary row's binding. Multiple numbers may denote one ID. The
   primary must be the first header entry, numbered zero in v5 or one
   in this v4 profile. The CU name must match that entry byte for byte.
3. Define `History` from the compiler's independent emission, file-number
   allocation and input-read events for this execution. Prove `Witnessed`
   for the observations. It requires emission of this image and CU and
   a unique allocation and read wherever the observer supplies a value.
   `checkUnit_sound` then proves both `Linked` and `Identified`.
   `row_identity` extracts the unique compiler ID and input snapshot for
   each emitted row, including coincident rows. The conclusion contains
   no caller inventory.

The [kernel example](../../../Silmaril/Dwarf/Line/FileChecks.lean) proves
the witness for a small independent history. A same-size substitution
passes the executable check when no digest is present. The example
proves that the substituted bytes cannot have a witness in that history.
The library does not infer a compiler trace from ELF or certify that a
file reopened later still contains the bytes the compiler read.
PC-to-source truth remains a separate `CorrectOn` obligation.

## DIE and PC attribution

Use [Attribution.Defs](../../../Silmaril/Dwarf/Line/Attribution/Defs.lean)
for the opt-in API. [Attribution.Thms](../../../Silmaril/Dwarf/Line/Attribution/Thms.lean)
is also exported by `Line.Thms`. This interface connects [Bindings](bindings.md)
to the CU and file checks above. Existing Line and Bindings policies are unchanged.

1. Supply the same ordinary `image`, CU header offset and compiler `inputs`
   as for `checkUnit`. In `Attribution.Samples`, list the expected DIE
   `points`, operation pointers `pcs` and expected `sources` for each PC.
   Use compiler input IDs for file identity.
2. Call `Attribution.check image start inputs sample`. It loads the CU
   and its statement list from section bytes, checks every file and row,
   and compares all the requested points and PC answers. On success it
   returns the original `UnitTable`. An empty sample checks only the
   object, CU and file inventory.
3. For more queries against that table and the **same** inputs, use
   `Attribution.point ut inputs anchor policy withColumn` or
   `Attribution.lookup ut inputs pc`. These reuse the inventory.
   They do not recheck paths or file contents. A query outside the
   sample has no independent source comparison.

### Concrete DIE points

The anchor names an object and a section-relative DIE offset. The entry
must start there in the selected CU. DWARF 4/5 §2.14 declaration
coordinates use `DW_AT_decl_file`, `DW_AT_decl_line` and optionally
`DW_AT_decl_column`. Call coordinates use the corresponding
`DW_AT_call_*` attributes on an inline instance (§3.3.8.2) or a v5
call-site DIE (§3.4.1). The model reads the concrete attributes, including
nonnegative implicit constants. It does not follow abstract origins,
inherit from specifications or infer a call chain from line rows.

A point with `column := none` requests line precision. Missing file,
zero or absent line, and missing or zero requested column fail. There
are two independent file-number choices.

* `policy` defaults to `.section214`, which treats DIE file zero as
  unspecified. Choose `.dwarf5Primary` for producers that use zero
  to name the primary file. Both the CU and line table must be v5.
  This choice has no effect on line-machine file numbering.
* `primary4` defaults to `none`, retaining the original inventory
  check. DWARF 4 §§6.2.4 and 6.2.5.3 permit other primary positions
  and dynamic file definitions. With `some n`, both versions must be
  v4. Entry `n` in the final table must name the CU's primary input,
  match its name exactly and have directory zero. The working directory,
  every numbered file and every row are still checked.

### Truth and query results

`lookup` returns an error for an invalid pointer or unresolved file.
A successful empty list is a gap. A `none` element reports line zero.
Each positive line carries the compiler file ID, line, column and
discriminator. All covering intervals are returned in emission order.
Sample comparison checks set equality. A PC can have multiple origins
and a source can cover disjoint ranges. A declaration, an inline call
and the instruction inside the callee may name different source lines.

`inventory_sound` proves unique reads for all numbered files given
`Witnessed`. `point_sound` states the concrete numeric attributes and
requested precision. `lookup_exact` characterizes membership using
adjacency, half-open coverage and independent file reads.
`check_sound` proves `Correct` from successful checking and `Evidence`.
The latter requires a compiler history, an independent relation for
the requested points, coverage of the compiler's operation domain and
exact reference answers on that domain. The theorem asserts the requested
DIE facts and both directions of PC agreement. It does not discover
omitted entities or instructions, or certify that a PC belongs to a
particular DIE's function. Split CU coordinate lookup, supplementary
object selection and symbol resolution lie outside this interface.

## File metadata and split strings

Both v5 schemas retain the ordered content/form pairs. Use
`Header.directoryTable` for directory metadata, `Header.fileSchema` for
the file schema and `Matrix.files` for all file values. File and directory
entries preserve path, directory index, numeric or block timestamp, size,
16-byte MD5 and ordered vendor fields. Absent directory index defaults
to zero. Its presence is visible in the schema. Vendor codes
`0x2000`–`0x3fff` with §6.2.4.2 forms are consumed as opaque signed,
unsigned or byte values. Vendor references stay as offsets or indices.
No vendor semantics or directory metadata truth is asserted.

`File.Describes` compares a nonzero size with actual byte length, a
nonzero numeric time or an opaque time block with the captured time,
and any MD5 field with `Digest.md5` of the captured bytes. Numeric zero
time and size mean unavailable. The digest calculation follows
[RFC 1321 §§3.1–3.5](https://www.rfc-editor.org/rfc/rfc1321#section-3).
The checks include a kernel test vector and executable padding tests.
No collision resistance or separate algorithm equivalence theorem is
assumed or claimed.

For a standalone v5 DWO, set `Context.split := true` and map `.line`,
`.strOffsets` and `.str` to that object's suffixed sections. The reader
accepts a file-only contribution with inline paths or `strx` and
`strx1`–`strx4`. `splitString_sound` witnesses the complete same-format
v5 offsets contribution, zero padding, whole indexed entry and NUL-
terminated destination bytes. There is no inherited skeleton base or
`.debug_line_str.dwo`. Multiple offsets contributions, direct string
pointers, a v4 split header and a nonempty split program are rejected.
This covers the specialized table in §7.3.2.2 and Appendix F.1, subject
to [200602.1](https://dwarfstd.org/issues/200602.1.html),
[221203.1](https://dwarfstd.org/issues/221203.1.html) and
[211102.1](https://dwarfstd.org/issues/211102.1.html).
Package selection, split-unit inheritance and macro or type-unit
references to the table remain separate.

## Standards and profile

The model follows [DWARF 5](https://dwarfstd.org/doc/DWARF5.pdf),
[the pinned errata](errata.md) and
[DWARF 4](https://dwarfstd.org/doc/DWARF4.pdf). Versions refer to the line
header. Both support DWARF32 and DWARF64 and either byte order.

| Sections | Implemented behavior |
| --- | --- |
| §§6.2.1–6.2.3 | All line registers, initial file 1 in both versions, end markers retaining only the meaningful address. |
| §6.2.4, v4 | NUL-terminated directory and file lists, implicit directory zero, files numbered from one, timestamps and sizes. |
| §§6.2.4–6.2.4.2, v5 | Counted tables with unique content codes. Directories and files start at zero. Ordinary paths use `string`, `strp`, `line_strp` or `strp_sup`. File fields support directory index, timestamp including block, size and 16-byte MD5 with the standard numeric forms. |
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
Range-key equality remains structural. For POSIX byte spellings,
`key.resolvePosix imageDir` performs the three anchoring steps.
`resolvePosix_iff` characterizes success by `FileKey.Names`, and
`FileKey.Names.unique` proves uniqueness of the resulting spelling.
A lone dot retains the base. An absolute component replaces it.
The resolver requires an absolute image directory and nonempty
compilation and file names, with no embedded NUL. Embedded dots,
parent components and repeated slashes are preserved. No symlink,
case, drive-letter or filesystem canonicalization is implied.

### Limits

* The profile rejects segmented addressing, unsupported content/form
  pairs, unknown instructions and v5's deprecated define-file instruction. It
  does not silently skip these or claim a partial matrix.
* Header and extended lengths must match exactly. File names must be
  nonempty and directory indices in range, even for absolute names. File
  indices are resolved at row emission. Duplicate schema fields, unexpected
  standard operand counts, line underflow, address overflow, backwards
  operation moves within a sequence and unfinished sequences are errors.
* An IR program need not have a byte encoding. `run` checks machine
  parameters and effects. The byte grammar adds encoding constraints.
  No ELF loading, relocation application, general DIE linkage, inline call chains,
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
lake env python3 tests/dwarf/Line/files.py
lake env python3 -B tests/dwarf/Line/attribution.py
```

The optional [oracle](../../../tests/dwarf/line_oracle.py) needs GCC, Clang,
objcopy and llvm-dwarfdump with an OpIndex column. Set `DWARFDUMP` to
select a versioned binary. It compiles a small linked x86-64 fixture at
`-O0` and `-O2` in each version, runs the
[section client](../../../examples/dwarf/Line.lean), and compares every
ordinary row register and end address with LLVM. The client takes three raw
section files and accepts a single little-endian contribution. The compiler
comparisons are executable tests. The theorems in `Line.Checks` use kernel reduction.

The [file tests](../../../tests/dwarf/Line/files.py) also need readelf.
They use a [two-input client](../../../examples/dwarf/Line/Files.lean)
with fixed fixture-specific file numbers and independent source files.
They check missing and substituted headers, modified Clang v5 source
bytes, a GCC file-only DWO and MD5 against Python at 11 message sizes.
These runs exercise the observer. They do not prove a GCC or Clang
execution satisfies `Witnessed`.

The [attribution tests](../../../tests/dwarf/Line/attribution.py) link
two original C units at `-O2` and never execute the image. The
[client](../../../examples/dwarf/Line/Attribution.lean) locates two
declarations by name and one inline DIE by tag in the second CU.
Their expected coordinates are fixed from the source. The ELF symbol
table supplies the PC of a labeled instruction in the header via
`nm`. The test rejects the caller's location at that PC and a DIE
from the other CU. GCC 14 and Clang 19/23 exercise both DWARF versions,
including primary number two in Clang v4 and file zero in Clang v5.
These are comparisons on one PC and three DIEs per image. The
[kernel example](../../../Silmaril/Dwarf/Line/Attribution/Checks.lean)
proves the independent evidence and the end-to-end result for a
synthetic image, including overlaps, a line-zero report and a gap.
