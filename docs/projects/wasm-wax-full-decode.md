# Wax full target: binary decoder

This track reads back the binary encoding of the full Wax target: the extended
WebAssembly syntax `Full.Compile.Target` of
[Wax full lowering](wasm-wax-full-lowering.md) (track T1, pull request #7691). The
reference is the binary reader `src/lib-wasm/wasm_parser.ml` of
[ocsigen/wax](https://github.com/ocsigen/wax/tree/a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047)
`v0.3.0` (commit `a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`, Apache-2.0). The goal is
byte-exact round trips of full-feature modules (C6/C7) without first restricting them
to the Core-only `Silmaril.Wasm.Module`.

Out of scope:

- the certified Core decoder `Binary.Core.Decode`;
- the decompiler's input wrapper (pull request #7689);
- the module writer (track T2);
- the `name` section reader, which belongs to a separate task.

## Modules

| Module | Contents |
| --- | --- |
| `Full.Compile.Binary.Decode.Ops.Defs` | One complete list per operator family. The decoder's lookup `ofCode` searches it with the encoder's own table (`unOpCode`, `vecBinOpCode`, …), so the two cannot drift. |
| `Full.Compile.Binary.Decode.Ops.Thms` | Each list is complete (case analysis). `ofCode` inverts the encoder's table (kernel `decide`). Readback corollaries per family: `vecBinOpCode op = some c → ofCode … c = some op`. |
| `Full.Compile.Binary.Decode.Defs` | The reader, described below. |
| `Full.Compile.Binary.Decode.Tests` | Checked readback laws against the T1 writers, normalization cases, and error cases. |
| `Full.Compile.Binary.Decode.Corpus.{Data,Tests}` | Upstream corpus fixture and its readback. |

### The reader

The reader is a state monad `Dec` over a byte cursor. It reads:

- LEB128 with `⌈N/7⌉`-byte and range limits, using the algorithm of `Binary.Core.Decode.readU`/`readS`;
- value, reference, heap, storage and field types;
- limits;
- global and table types;
- function, struct, array and `cont` composite types, with `describes`/`descriptor` clauses;
- subtypes and recursion groups;
- `memarg`, block types, catch and `on` clauses, cast flags;
- every instruction of `Target.Instr` on `Spelling.binary`, including `0xFB`, `0xFC`, `0xFD` and `0xFE`;
- `expr`.

The entry points are `run`, `instrsOf` and `exprOf`. They require the whole input to be
consumed and every hint to be attached.

### Covered families

Each target family keeps its own fields. None is folded into a Core-only form.

- **Threads.** The `shared` limits bit (`0x02`), and all 66 `0xFE` operations read
  through `Target.Atomics.ofOpcode?`, plus `atomic.fence` with its reserved `0x00`
  byte.
- **Custom page sizes.** Limits bit `0x08`, for memories only, with the `u32` exponent.
  memory64 is bit `0x04`, and limits and offsets are `u64`.
- **Descriptors and exact references.**
  - Heap type `0x62 u32` gives `HeapType.exact`.
  - `0x4C x` gives `describes` and `0x4D x` gives `descriptor`.
  - `0xFB 0x20`–`0x26` are the descriptor instructions.
- **Wide arithmetic.** `0xFC 0x13`–`0x16`.
- **Stack switching.**
  - The `cont` composite type `0x5D` must name a type index. Any other heap type is the
    error `contNotTypeIndex`.
  - Heap types `cont` and `nocont`.
  - Instructions `0xE0`–`0xE6`, with resume tables.
- **Legacy exception handling.** `try` with `catch`* and an optional `catch_all`, next to
  `try_table`. `delegate` (`0x18`) has no target constructor and gives the error
  `delegate`.
- **Hints.** The caller passes `(offset, Hints)` pairs, read from the
  `metadata.code.{branch_hint,instr_freq,call_targets}` sections, along with the
  `origin` of the body. With `origin` set to the size of the locals vector, offsets are
  body-relative as upstream writes them. Each instruction whose offset carries hints is
  wrapped in `hinted` nodes, outermost first, which inverts the encoder's hint
  collection. A hint that lands on no instruction start is the error `orphanHint`.

### Decoding is not validation

A successful decode means only that the bytes are well formed. Indices are not
resolved, types are not checked, and feature gating is the validator's job (track T5).

The decoder accepts some well-formed but invalid encodings that the T1 encoder refuses:

- a lane index at or above the lane count;
- a `shuffle` lane of 32 or more.

So the readback domain is the encoder's success domain, not every decodable input.

Every error is an `ErrorKind` with the input offset where it was detected:

- `unexpectedEnd what`
- `lebTooLong` and `lebOutOfRange` (field width)
- `unknownOpcode prefix code`
- `badValType`, `badHeapType`, `badCompType`, `contNotTypeIndex`, `tooManySupertypes`
- `badBlockType`, `badMutability`, `badLimitsFlags`, `badPageSize`, `badMemArgFlags`
- `badCastFlags`, `badCatchKind`, `badOnClause`, `badFenceByte`
- `badTerminator found expected`, `delegate`
- `badUtf8`, `orphanHint`, `trailingBytes`

### Normalization

The decoder sends a byte sequence to a single target value. Re-encoding gives the
encoder's canonical bytes, which differ from the input only in these cases:

- non-minimal LEB128, including padded prefix sub-opcodes;
- `0x63 ht` for a nullable abstract reference;
- an explicit empty `else`;
- a `memarg` with bit 6 set and memory 0;
- `0x4F 0x00` (final, no supertypes);
- a one-member `0x4E` recursion group.

Type and parameter names come back as `none`, since the binary format does not carry
them. The `name` section is read separately.

### Differences from upstream's reader

The rejection classes are the same as upstream's: limits flags, page size exponent
above 64, `memarg` flags of 128 or more, cast flags, single-byte value-type
discriminators, and `delegate`. Two cases are stricter or more precise than upstream:

- A negative `s33` block type that is not a value type is an error. Upstream keeps it as
  a negative type use.
- Every failure is a typed error with an offset, not an exception carrying a string.

## Evidence

```sh
lake build --wfail Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Ops.Thms \
  Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Tests \
  Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Corpus.Tests
```

- **Ops readback (proved).** Every operator family is complete, and the decoder's
  lookup inverts the encoder's table.
- **T1 goldens.** The nine reference-compiler function bodies of
  `Full.Binary.Tests` decode, and re-encode to the same bytes. The branch-hint body
  gets its hints back at body offsets 5 and 10.
- **Every operator through the full decoder.** This covers each `unOp`, `binOp`, vector
  operator, load and store, lane operation, and all 66 atomics. Each one the encoder
  accepts decodes to the same operator.
- **Every instruction family.** For each family, encoding, decoding with the recorded
  hints and re-encoding gives the same bytes and hints. Hints on structured
  instructions and inside their bodies are included.
- **Types.** Sample types and limits decode back to themselves, up to names. The
  samples cover function, struct and array types with packed fields, `cont`,
  `describes`/`descriptor`, rec groups, shared, page-size and memory64 limits, table
  and global types.
- **Upstream corpus.** `tests/wax-full/decode/corpus.py` compiles every `.wat`/`.wax`
  file under upstream's `test/` with the checksum-verified `v0.3.0` release binary
  (`-X custom-descriptors -X compact-import-section`). 299 of the 790 files compile;
  the rest are negative tests. From these it keeps the distinct items: 133 type
  sections, 10 memory sections and 591 function bodies. Each decodes and re-encodes
  byte for byte.
  - The bodies include 14 with atomics, 22 with stack switching, 6 with wide
    arithmetic, 10 with legacy `try`, 13 with `try_table`, and 2 with descriptor
    instructions.
  - The type sections include 11 with `cont` types and 2 with descriptor clauses.
  - The memory sections include shared and custom-page-size memories.

  To regenerate the fixture:

  ```sh
  python3 -I tests/wax-full/decode/corpus.py path/to/wax-linux-x86_64 path/to/wax-src \
    Silmaril/Wasm/Wax/Full/Compile/Binary/Decode/Corpus/Data.lean
  ```

## Whole-module decoding

`Decode.Module.decodeModule` reads a binary into the shared module shape `Target.Output`
of pull request #7704 (payload, metadata, encoding). Next to the `Output`, it returns:

- `layout`: every section's id and, for a custom section, its name, in input order;
- `extras`: custom sections kept verbatim, with their offsets;
- `outside`: input the shape cannot hold;
- `normalized`: input the shape holds, but that the writer would write differently.

It is structural only. The checks it makes are the ones the binary format makes. It
does not import the target validator (#7705); validation is a separate step.

| Module | Contents |
| --- | --- |
| `Decode.Sections.{Defs,Thms}` | Header check and section framing (`splitModule`), on byte lists. Proved readback laws (below). |
| `Decode.Module.Defs` | Payload decoders for sections 1–13, the section policy, code metadata, `decodeModule`. |
| `Decode.Module.Tests` | The writer's golden module (upstream bytes) and its single-section mutations, with exact offsets. |
| `Decode.Module.Corpus.{Data,Tests}` | The independent corpus of #7729: 118 modules. |

### Section policy

- **Order.** Non-custom sections may appear at most once each, in the order 1, 2, 3, 4,
  5, 13, 6, 7, 8, 9, 12, 10, 11. A misplaced or repeated section is `sectionOrder id
  previous`. An id above 13 is `unknownSection`.
- **Exact sizes.** A payload must be consumed exactly (`sectionSizeMismatch id size
  consumed`). A payload that runs past the end of the module is `sectionOverrun`.
- **Cross-section checks.** Function and code counts must agree
  (`functionCodeMismatch`), and the data count must match the data section
  (`dataCountMismatch`). A data count that is absent while there is data, or present
  without data, is a `normalized` entry, because the writer always writes it exactly
  when there is data.
- **`name`.** Read with the repository's `Binary.Names.readNameData` (#7707), not a
  reader of its own.
  - Broken subsection framing is the error `nameSection`.
  - Each subsection that reader skips is reported as `outside nameIssue`.
  - A second `name` section is kept in `extras` and reported.
- **`target_features`.** Read into `Metadata.targetFeatures`. A repeated section is
  concatenated, as upstream does, and reported.
- **Hints.** The `metadata.code.{branch_hint,instr_freq,call_targets,compilation_priority}`
  sections are read into `Metadata.code`. Body offsets are matched to instruction
  starts, then converted to the shape's instruction ordinals with `Target.detachHints`.
  Errors:
  - a hint section after the code section: `metadataAfterCode`, as upstream;
  - a function without a body: `hintFunction`;
  - an offset inside an instruction: `hintOffset function offset`, at the module
    offset of that byte;
  - a section repeated, or an offset repeated within one section: `duplicateHint`.

  Hints from different sections at one offset merge.
  - Reported in `outside`: a payload tail past the value, which is dropped under the
    proposals' extension rule, and a priority at a nonzero offset.
  - Reported in `normalized`: a branch byte other than 0 or 1.
- **Other custom sections** (producers, `sourceMappingURL`, unknown names) are kept
  verbatim in `extras` with their offset and position, and reported in `outside`.
  None is dropped silently.
- **Placement.** The writer puts `name` last, `target_features` after the last
  non-custom section, and the hint sections just before code, in its order. A
  metadata section anywhere else is reported as `normalized placement`.
- **Other normalizations reported:**
  - empty sections;
  - local declarations not in maximal runs;
  - a `0x7F` import group with a shared description, which the writer writes as `0x7E`;
  - element-segment flags other than the writer's choice;
  - data flag 2 on memory 0.

  Inside instructions and types, normalizations are not reported: non-minimal LEB128
  and the long forms are listed in the instruction decoder's normalization section
  above.
- **Outside the target syntax.** Legacy `delegate` and `rethrow` are the errors
  `delegate` and `outsideTarget "rethrow"`, as upstream rejects both. An empty compact
  import group is dropped and reported.
- **Implementation limit.** At most `maxLocals` (50 000) locals per function, the same
  limit as the Core decoder. Above that the error is `tooManyLocals`, where upstream
  allows up to 2³²−1.

### Encoding choices

The decoder fills `Encoding.importGroups` so that the writer reproduces the input's
groups:

- a `0x7F` group of `n` imports becomes `byModule n`;
- a `0x7E` group of two or more becomes `byModule n` (the writer turns a shared-description
  `byModule` back into `0x7E`);
- a `0x7E` group of one becomes `byModuleAndDesc 1`.

`labelNames` is left at `true`.

### Proved: the section-layer readback law (`Decode.Sections.Thms`)

- `uleb?_uleb`: the bounded reader inverts `uleb`.
- `splitSections_frames`: concatenated frames split back into exactly their ids and
  payloads.
- `sect_ok`: a successful `sect id c` appends `frame (id, bytes of c)`.
- `splitModule_write`: a module written as the header followed by `sect`s, which is
  how `Binary.output` writes every section, splits back into exactly the ids and
  contents its section encoders produced. Custom sections are included.

The payload layer is checked rather than proved, by the tests below.

### Checked

- **Golden module.** The writer's golden module is the reference compiler's bytes for
  `tests/wax-full/encode/module.wat`. It decodes with:
  - metadata equal to the fixture's: names, hints at ordinals 4, 15 and 20, and the
    compilation priority;
  - encoding equal to the fixture's: import groups;
  - bodies that are hint-free;
  - no flags.

  It re-encodes byte for byte, and its exact layout is pinned.
- **Mutations.** Single-section changes of the golden module check every policy above,
  with exact module offsets:
  - a hint inside `br_if`'s immediate, at module offset 342 + 13;
  - a hint section after code, at 382;
  - a misplaced tag section, at 114;
  - a trailing byte in the memory section, at 119;
  - a truncated `name` section;
  - an unknown custom section kept at offset 8;
  - a `name` section moved first, which reads the same names;
  - `target_features` twice, and in its canonical place;
  - import groups.
- **Independent corpus (#7729).** The corpus has 118 modules: its 20 byte-written
  binaries, checked against their recorded SHA-256, and its 98 `.wat` cases compiled
  with the pinned wasm-tools 1.262.0 (`tests/wax-full/decode/module_corpus.py`).
  - 8 are rejected with the exact pinned error and offset: 6 malformed binaries, plus
    `delegate` and `rethrow`.
  - The 2 well-formed but invalid modules decode.
  - All 110 decodable modules reach a writer fixpoint.
  - 94 come back byte for byte. The other 16 are pinned with their flags:
    - unknown, producers and `sourceMappingURL` sections, kept in `extras`;
    - `name` placed first;
    - empty sections;
    - split local runs;
    - an element flag choice;
    - an absent data count;
    - the four `padded_*` cases, whose non-minimal LEB128 is normalized without a flag.

## Readback proofs: the payload layer

`Decode.Readback.Thms` proves readback laws for section payloads, in dependency order.
Each law has the same form: for an input within the stated `Fits.*` bounds, the
writer's encoder succeeds and appends some bytes `bs` (`Emits`). The decoder's reader
then reads exactly `bs` back (`Reads`) as the input, up to `Norm.*`.

Three ingredients appear in the statements:

- **`Emits` and `Reads`** (`Decode.Readback.Defs`) are judgements over a byte list.
  `Reads` holds for any cursor position and any bytes that follow, so the laws compose
  with `>>=`.
- **`Fits.*`** are the bounds under which the writer succeeds and the reader agrees:
  - every index fits a `u32`, every limit a `u64`, every vector length a `u32`;
  - a page-size exponent is at most 64, and tables have no page size (the reader
    rejects both, as upstream does);
  - locals are at most `maxLocals`;
  - an import group is non-empty, and a `0x7F` group of two or more does not share one
    description. The writer's `importEntries` guarantees the latter by writing such
    groups as `0x7E`.
- **`Norm.*`** erases what the binary format cannot carry:
  - the names of types, struct fields and parameters;
  - the grouping choice between `byModule n` and `byModuleAndDesc n` for `n ≥ 2`
    (`Norm.importGroup`).

| Layer | Theorems |
| --- | --- |
| Primitives (proof module) | `reads_readU`/`reads_readS` on `uleb`/`sleb`, `reads_readU_sleb` for the indices upstream writes with its signed writer, byte strings, vectors (`rb_vec`). |
| Types | `rb_heapType`, `rb_refType`, `rb_valType`, `rb_storageType`, `rb_fieldType`, `rb_globalType`, `rb_limits`, `rb_tableType`, `rb_subType`, `rb_recType`, and `rb_types` for the type section. |
| Imports | `rb_importDesc` covers exact function imports (`0x20`) and tags. `rb_importEntry` covers single, `0x7F` and `0x7E` entries, and `rb_importSection` the section. |
| Declarations | `rb_functions`, `rb_table_noInit`, `rb_memories`, `rb_tags`, `rb_exports`, `rb_start`, and `rb_name` (in the proof module). |
| Code | `rb_locals`: the writer coalesces local runs, and the reader expands them and reports the runs as maximal. |
| Instructions | `rb_instr` covers every hint-free instruction the writer accepts (`Fits.instr`), at any depth. That includes `try_table` and legacy `try`, memory, atomics, SIMD and relaxed SIMD, constants, numeric operators, casts, typed `select` and resume tables. The proofs are split by family across `Instr`, `InstrRef`, `InstrControl`, `InstrNumeric`, `InstrMemory` and `InstrSimd`, and assembled in `InstrAll`. The writer's bytes start with a non-terminator, and `instr` reads them back with fuel above three times their length. `rb_expr` and `exprOf_expr` cover whole expressions without a hint table. |
| Section entries with expressions | `rb_table` (with or without an initializer), `rb_global`, `rb_elem` (every writer encoding; no flag normalization reported), `rb_data`, and `rb_codeBody` (locals and a hint-free body, through the calls `decodeBodies` makes). |
| Hint join | `detach_attach`: on a hint-free body (`HintFree.list`), detaching what `Target.attachHints` attached gives back the body and the hints, sorted by ordinal (`HintsSorted`). `detachHints_hintFree`: the body `detachHints` returns is always hint-free, so decoded payload bodies never carry a `hinted` node (the T7 bridge's `NonRep.hint` cannot fire on decoder output). |

The section framing above these payloads is proved by `splitModule_write`
(`Sections.Thms`). The proofs use only `propext`, `Classical.choice` and `Quot.sound`.

**Module level (proved).** `decodeModule_outputBytes` gives module readback, scoped to outputs without metadata and import groups. If `outputBytes o = .ok b`, `Fits.module o.payload`, `o.metadata = {}` and `o.encoding.importGroups = []`, then `decodeModule b = .ok d` with:
- `d.output.payload = o.payload` with type names erased (`Norm.recType`);
- empty metadata;
- encoding `{ importGroups := [], labelNames := true }`;
- empty `outside`, `normalized` and `extras`.

`Fits.module` (in `Readback.Defs`) collects the per-section bounds and `functions.length = code.length`. The section and body sizes come from writer success.

**Module level with names, features and import groups (proved).** `decodeModule_outputBytes_meta` extends it to outputs without code metadata. If `outputBytes o = .ok b`, `Fits.module o.payload`, `o.metadata.code = []`, and every import group is non-empty (`groupSize g ≠ 0`) and the groups do not run past the imports (`(gs.map groupSize).sum ≤ imports.length`), then `decodeModule b = .ok d` with:
- `d.output.payload = o.payload` with type names erased;
- `d.output.metadata = Norm.metadata o` (sorted name maps, label names as the encoding writes them, the target features);
- `d.output.encoding = Norm.encoding o.payload.imports.length o.encoding`;
- empty `outside`, `normalized` and `extras`.

The feature and name bounds come from writer success. The proof (`Proofs/…/Readback/ModuleMetadata.lean`) composes the import-grouping laws, `rb_targetFeatures` and `readNameData_namePayload` with the custom-section walk and `placementIssues` at the `target_features` and `name` positions.

**Hint offsets (proved separately).** `exprOf_attachHints` and `detach_exprOf_attachHints` decode against the writer's own hint table. `exprOf_expr_hints_agree` generalizes them to any table and any origin `k`: the decoder sees a table only through `hintsAt` (the hints at one offset, in table order), so any table with the same `hintsAt` at every offset as the writer's table moved `k` bytes on gives the same expression. For tables with distinct offsets, `hintsAt_perm` shows a permutation is such a table. `attachHints_hints_sorted` shows the writer's table for a body has strictly increasing offsets, so its offsets are distinct. `detach_attach_sortByIdx` drops `detach_attach`'s sortedness hypothesis: hints with distinct ordinals, in any order, detach to `sortByIdx hs`, the order `Norm.code` uses. `readHintSections_codeHints` reads the writer's four `metadata.code.*` sections into a `HintTable` that agrees with the writer's non-empty hints offset by offset (`hintsAt`), with its priorities and no flags; `decodeBodies_ok_table` and `rb_codeBody_hints` run the bodies against such a table.

**Module level with code metadata (proved).** `decodeModule_outputBytes_code` composes these. Besides the hypotheses of `decodeModule_outputBytes_meta` without `o.metadata.code = []`, it asks that the code metadata name each function at most once, give each function distinct ordinals, carry hints that fit (`Fits.hints`: a frequency is a byte, call targets and their payload size fit a `u32`), and have `u32` priorities. Empty hint records (`{}`) are allowed: `outputBytes_dropEmptyHints` shows that the writer gives the same bytes for `dropEmptyHints o`, which removes them, and `Norm.code` drops them too (`EmptyHints.lean`). The conclusion is the same, with `Norm.metadata o` now including `Norm.code o.metadata.code`. Writer success gives that every metadata index names a body, that every body's hints attach, and the body, section and function-index bounds. The proof (`ModuleMetadata.lean`) locates the writer's sections in the walk (`runs_hints`), reads `decodeModule`'s loop as `readHintSections`, checks `placementIssues` for the sections between the data count and code (`placement_hints`), and decodes the bodies against the table. Two facts it needs beyond the hint-table laws: the values of the writer's per-body hint table are the attached hints (`HintValues.lean`), and a function whose index does not fit a `u32` carries no hint and no priority (`big_no_hints`).

**Not proved yet:**
- **Empty hints in code metadata:** a hint with no field is not written, and `Norm.code` drops it, but the module theorem assumes there are none (the decoder's table then agrees with the writer's at every offset).
- **Several `hinted` wrappers on one instruction:** not covered, since `attachHints` never produces them.

**Hypotheses.** `Fits.instr` collects the writer's acceptance conditions:

- indices and vector lengths fit a `u32`;
- opcode tables have an entry: `unOpCode`, `loadSCode`, `storeSCode`, the atomics table and the SIMD tables;
- lanes are below their lane count;
- `v128` immediates have 16 bytes, and shuffle lanes are below 32.

It adds one bound of the reader's own: in `Fits.memArg`, `log2 align < 64`. `hinted` nodes are excluded. The section predicates `Fits.table`, `Fits.elem` and `Fits.data` add `u32` lengths and exclude declarative data segments, which the writer rejects.

**Resolver goldens.** `Wat.ModuleTests` (#7744) now decodes each byte golden the
resolver and writer produce, and checks four things for each:

- the bytes are byte-identical under `Decoded.reencode`;
- `outside`, `normalized` and `extras` are empty;
- the metadata and encoding equal the resolver's, up to `Norm.metadata` and
  `Norm.encoding`;
- the payload writes the same bytes as the resolver's.

`Norm.code` is the normal form for the composed law with T5's `checkMetadata` (#7742).
`checkMetadata` requires distinct ordinals and distinct functions, but not sorted or
non-empty entries; `Norm.code` adds both.

## Byte identity, writer fixpoint and validity

`Decode.Module.Defs` keeps three properties of a binary `b` apart:

- **`ByteIdentical b`**: `b` decodes, and re-encoding gives back `b` exactly.
  Re-encoding (`Decoded.reencode`) is the writer's `outputBytes` with the kept-aside
  custom sections spliced back in by `restoreExtras`.
- **`WriterFixpoint b`**: decoding `b` and writing it gives bytes `w`, and decoding `w`
  and writing it gives `w` again. Every normalized input reaches a fixpoint without
  being byte-identical.
- **Validity** is a third property, decided by the target validator (#7705). The
  intended composition is `decodeModule b` followed by
  `checkModule d.output.payload cd`. The decoder never validates, and byte identity
  implies nothing about validity: the corpus's two invalid modules are byte-identical.

On the independent corpus (#7729):

| Modules | Count |
| --- | --- |
| Decode successfully | 110 |
| Writer fixpoint | all 110 |
| Byte-identical | 97 (94 from the writer alone, 3 more once their extras are restored) |
| Fixpoint only | 13, each listed in `Decode.Module.Corpus.Tests` |

`byteIdentical` and `writerFixpoint` are decidable versions of the two properties for
tests.

## Preserved and unobservable distinctions

The decoded model `Decoded` is the `Output` together with its `layout`, `extras`,
`outside` and `normalized`. An input distinction falls into one of three classes.

**Preserved in `Output`.** The re-encoded bytes keep these distinctions:

- block types given by type index;
- exact references and exact function imports;
- shared, memory64 and custom-page-size limits;
- `describes` and `descriptor` clauses;
- legacy `try`;
- hints, by ordinal;
- names and `target_features`;
- import groups up to `Norm.importGroup`.

**Preserved in `extras`.** Custom sections outside the shape are kept verbatim with
their position (`Extra.after`), and `restoreExtras` puts them back. They are also
reported in `outside`. This covers producers, `sourceMappingURL`, unknown names, and a
second `name` section.

**Reported, but not in `Output`.** These distinctions are lost from the model. A flag
in `normalized` or `outside` says they were there:

| Input distinction | Flag |
| --- | --- |
| Placement of `name`, `target_features` and `metadata.code.*` | `normalized placement` (plus `layout`) |
| An empty non-custom section | `normalized emptySection` |
| A data count absent with data, or present without data | `normalized dataCount` |
| Local runs that are not maximal | `normalized localRuns` |
| A `0x7F` group with a shared description | `normalized importGroupShared` |
| Element and data segment flags | `normalized elemFlags`, `dataFlags` |
| A branch-hint byte above 1 | `normalized branchHintValue` |
| A repeated `target_features` section | `normalized targetFeaturesMerged` |
| A hint payload tail, or a priority at a nonzero offset | `outside` |
| A `name` subsection the reader skipped | `outside nameIssue` |
| An empty import group | `outside emptyImportGroup` |

**Not observable at all.** The decoded model cannot see these, and nothing flags them:

- non-minimal LEB128 anywhere: section sizes, counts, indices, immediates, constants,
  and the prefix sub-opcodes of `0xFB`/`0xFC`/`0xFD`/`0xFE`;
- `0x63 ht` for a nullable abstract reference type;
- a two-byte abstract heap type;
- `0x4F 0x00` (final, no supertype);
- a one-member `0x4E` recursion group;
- an explicit empty `else`;
- `memarg` bit 6 with memory 0;
- the order of hint entries in the input, since `Metadata.code` hints are sorted by
  ordinal;
- `byModuleAndDesc n` versus `byModule n` for `n ≥ 2` on the writer side.

The corpus's `padded_*` cases exercise the first class: they reach a writer fixpoint
without any flag. The `Norm.*` functions make the type-name and import-group cases
precise.

## Decoder API (for the decompiler, #7753)

All names are in `Silmaril.Wasm.Wax.Full.Binary.Decode`.

- **Whole modules.** `decodeModule : ByteArray → Except Error Decoded` returns:
  - `output : Target.Output`: the payload with hint-free bodies, the metadata (names,
    `target_features`, hints by ordinal, priorities), and the encoding (import groups);
  - `layout`, `extras`, `outside` and `normalized`, as above.
- **Errors.** `Error` is `{ offset, kind : ErrorKind }`, always a malformedness and
  never a validation failure. `delegate` and `outsideTarget "rethrow"` mark
  well-formed input that the target syntax cannot represent.
- **Pieces.** `exprOf` and `instrsOf` decode one instruction sequence, with an optional
  hint table and origin. `run` applies any reader to a whole payload. `splitModule`
  frames a module into sections.
- **Re-encoding.** `Decoded.reencode` writes a decoded module back, with its extras;
  `byteIdentical` and `writerFixpoint` are the two checks above.

The decompiler (#7753) decodes through the certified Core input stage (#7689), so it
handles only `Wasm.Module`s. For inputs outside that subset (threads, stack switching,
descriptors, wide arithmetic, legacy EH, custom page sizes, hints), `decodeModule`
provides the full target model. `outside` and `normalized` say what a decompiled module
cannot reproduce.

## Integration prerequisites

1. **T1 (#7691) must merge first,** then #7704 (module shape) and #7724 (instruction
   decoder). The module decoder is stacked on all three. It imports only their public
   headers: `Target.*`,
   `Binary.Encode.Defs` and `Binary.Leb.Defs`. If T1 renames constructors or opcode
   table functions, `Decode.Ops` follows.
2. **T2 module shape (#7704).** The module decoder targets `Target.Output` as #7704
   publishes it, along with `Target.detachHints` and `Module.numFuncImports`. It also
   uses the writer's `funcIndices?` to report element-flag normalization. If #7704
   changes the `Output` record, `Decode.Module` follows.
3. **Name section.** It is parsed by `Binary.Names.readNameData` (#7707), which is on
   `main`; this decoder only maps its result into `Target.Names`.
4. **LEB128 readback.** The laws that `readU` and `readS` read back the writer's
   `uleb n` and `sleb i` are proved in `Proofs/…/Decode/Readback/Basic.lean`, for this
   decoder's own readers. `readU` and `readS` use the algorithm of
   `Binary.Core.Decode.readU`/`readS`, whose grammar soundness is proved separately in
   `Binary/Core/Decode/Leb.lean`.

## The decompiler's byte entry

`Decode/Bridge/Thms` composes the module readback with T7's codec bridge
(`Bridge.Codec`). The decompiler's byte entry `Bridge.decodeTarget`, like the decompiler's
input stage, reads bytes with the certified Core decoder, which drops every custom section.
`decodeModule_encodeChecked`: on the bytes of `encodeChecked o`, under the writer bounds of
`decodeModule_outputBytes_code`:
- the Wax reader returns exactly `o.payload` (`toCoreModule` rejects type names, so
  `Norm.recType` is the identity there: `types_norm_of_toCoreModule`), its Core projection
  is the checked module `m`, and it also returns `Norm.metadata o` and `Norm.encoding` with no
  flags;
- with core framing, the Core decoder returns `m`, and `decodeTarget` returns exactly
  `toTarget m`.

This is a composition, not decompiler reconstruction. Bytes the Wax writer did not
produce are outside it. With compact-import framing only the Wax-reader half applies.
