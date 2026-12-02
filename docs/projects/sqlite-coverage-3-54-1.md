# SQLite 3.54.1 coverage matrix and definition map

This page audits what the library states about stock SQLite 3.54.1 databases,
measured against the pinned source and documentation. It covers the main
database file (b-trees, rows, overflow, ownership, freelist, pointer map,
reserved bytes, encodings), the SQL and catalog variants that decide what
those bytes mean, and the boundaries around WAL, sidecar files, ATTACH, the
VFS and extensions. It records what exists. It proposes no Lean changes and
claims nothing beyond the cited theorems and tests.

Snapshot: `origin/main` at `86a18540fa`, after #5765 (integrity slice),
#5657 (ordered chunk reads), #5635 (divider sources) and #5638
(written-image readback). Re-run the audit commands at the end after later merges.
Since the snapshot, #6337 added a standalone WAL reader (`Formats/Sqlite/Wal`).
The WAL row in §3 and open item 6 in §5 describe the snapshot, and no main-file
or VFS reader consumes the new module yet.
`File.verdict` (`Formats/Sqlite/File/Verdict`) was also added after the
snapshot. It separates the reasons `File.parse?` rejects a file, and the §1
rows and §5 include it.

Related pages: [Track E coverage](sqlite-track-e/coverage-v1.md) (API, VM and
architecture), the [integrity slice](../../Silmaril/Formats/Sqlite/Integrity/README.md)
(stock `quick_check`/`integrity_check` line by line), [file and record
readers](sqlite-file-format.md), [abstract VFS](sqlite-vfs.md), and the
[D1](sqlite-relational-d1.md) and [D2](sqlite-relational-d2.md) relational
models. This page links to them rather than repeating them.

## Authorities

| Authority | Exact identity |
| --- | --- |
| Source | Amalgamation `sqlite-amalgamation-3540100.zip`, SHA-256 `0a9c8e34352dad46006aa82836d5383bff9dc6bc9ce5a60553c05aa30e6ad1f9` ([releases.toml](../../corpus/sqlite/releases.toml)). It is vendored at `corpus/sqlite/upstream/sqlite-amalgamation-3540100/`, with `sqlite3.c` SHA-256 `0c657666d819f261cc4007526ad57e1669de9949df7a8ea847aa284a2bf0ee52` ([upstream.sha256](../../corpus/sqlite/upstream.sha256)). `SQLITE_SOURCE_ID` is `2026-10-16 14:45:20 555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76` (`sqlite3.h:151`). |
| Documentation | `https://sqlite.org/2026/sqlite-doc-3540100.zip`, 11961740 bytes, SHA3-256 `6ea5c0eff56c7fb305ca85e820070eacd96da44ae9edfb04d4c82d909540297b`. That value matches the one published on `sqlite.org/download.html`. Measured SHA-256: `e9f634ac28a4c7b48f5c389e4b08c039654ec1487512092b330ccfcfdc0816e0`. The archive is not vendored. |

SHA-256 of each cited page in that archive (`fileformat2.html` is byte-identical
to the live page Track E recorded on 2026-11-26):

| Page | SHA-256 |
| --- | --- |
| `fileformat2.html` | `905067afacc30583c9ee86778b532094cc1830c7ec7b5f019bcfd2eb9ded97a2` |
| `walformat.html` | `e47da418b1fa6bcdcef83373ae7851bbe390b0904649a7ab7124428a7bd91b72` |
| `wal.html` | `f3467b530b883d4a00574fe1a898b3d121ed72764ae28cf66941080ac0badb9e` |
| `lang_createtable.html` | `1a7bfceacd5f2012064bcb44cfc51a6b6dc994adac5e6119e2f3c2f3fdf36632` |
| `withoutrowid.html` | `0e5e50ba91f7b8dd5e1347c7dc617651670a4a9f6429bdc83ff6941318ee5215` |
| `stricttables.html` | `841b25cc7d55773425c5ec0928fd0eaf809b7d57c15e19029d7fbb130cafcd54` |
| `datatype3.html` | `af1844e46b9f8934131480582e99df10b47bc0569310a1854dc49857eeef6e6c` |
| `partialindex.html` | `5b0f221a16a93de821cbb0e7469b6777c39ae548a8598aaef215a72b5082fd5b` |
| `expridx.html` | `a666c62ecf704bacb85a66dfe94c5c2ee834d3244af440bb253f592a0baa6751` |
| `gencol.html` | `bfeda4cc84fe0e9c5aaa836bf0084eefbe71f58af2334ec8edcff6b94288f323` |
| `foreignkeys.html` | `2299228b9e7101b5d7baba741c12b61247627cc6ff11dcb03dd9df037fb25e32` |
| `lang_attach.html` | `a8e395ff7d8241eb06d65923a018661eccc160e45147a8078211f3c20ab21c03` |
| `tempfiles.html` | `b9c7f358075ecff93675207807188857377df0dc2b9052a46651de21acb84a79` |
| `vfs.html` | `6d5fd1867f1f94fc998eece56fe84bd668fe0ea0a2bf48a3020bd9ba3f94a6c5` |
| `c3ref/io_methods.html` | `9885b6a3109efa6c7ebff9130c1dc84cf9c9a1a7e5ac65f5f259d46346b5a24a` |
| `loadext.html` | `b52c314f2c9fd08dd47409b07c556321a4cc46bf6e7363f6ec4bd4e0e8121fb0` |
| `vtab.html` | `a44da29d005c3a2e28341f36c51c1f166445669ee3441275192a7ebe8a3d7bcb` |

In the tables below, `§x` is a section of the 3.54.1 page named in the row and
`c:N` is line N of the vendored `sqlite3.c`. Lean names are relative to
`Silmaril.` unless they are written in full.

## Legend

Status of the library's claim:

- **P** (proved): a theorem in the library for every input of the stated
  model, with only the hypotheses its statement shows.
- **P/c** (proved, conditional): the theorem carries a semantic premise that
  the caller must discharge. Examples are a handler law, a decoder
  `Realizes`, a caller-supplied `Interpretation`, or `Executor.Sound`.
- **T** (tested): an executable or `#guard` check against stock SQLite
  output. "3.54.1" means the pinned corpus binary was used. The integrity
  fixtures were generated with Python's SQLite 3.46.1 (see the topic README).
- **D** (defined): a definition or parser exists, but no theorem is stated about it.
- **A** (assumed): a trusted boundary, such as the schema `Interpretation`, a
  VFS handler law, or a caller-designated leaf.
- **O** (open): nothing in the library.

Verdict classes. Keep them apart:

- **SQLite-invalid**: stock 3.54.1 rejects the input. Examples are
  `SQLITE_NOTADB`, `SQLITE_CORRUPT`, an `integrity_check` message, or a
  constraint error.
- **Unsupported**: SQLite accepts the input, but it is outside the verifier's
  profile. The verifier makes no claim either way.
- **Stricter**: the verifier rejects input that stock SQLite accepts. This is
  sound and incomplete, never a claim that the input is invalid.
- **Undistinguished**: the reader returns `none` both for SQLite-invalid input
  and for unsupported input. `TableLeaf.read?` and `open?`, and
  `SqliteVfs…InteriorChild.selectChild?` behave this way. So does
  `Formats.Sqlite.File.parse?`, but `File.verdict` separates its rejections.

The integrity slice separates the first two classes with a proved
trichotomy (`check_pass_iff`, `check_unsupported_iff`, `check_invalid_iff`
in `Formats/Sqlite/Integrity/Check/Thms.lean`). For the file header,
`File.verdict` gives every `parse?` rejection an `invalid` or `unsupported`
reason. It is proved that these conditions characterize `parse?` exactly
(`parse?_isSome_iff` and the `verdict_*` theorems in
`Formats/Sqlite/File/Verdict/Thms.lean`). Which class each reason belongs to
is a citation of `sqlite3.c` lines, not a theorem. Every other reader should be
read as "`some` means within profile and decoded". It does not mean that
`none` is SQLite-invalid.

## 1. Main database file

| Feature (authority) | Library definition | Claim | Status and verdict notes |
| --- | --- | --- | --- |
| Magic string, page size encoding with 1 meaning 65536 (`fileformat2` §1.3.1–1.3.2; c:76071, c:76128–76136) | `Formats.Sqlite.File.parseHeader?`, `validPageSize`. Integrity: `LegalPageSize`, `pageSizeOfField` | `File.parseHeader?_frame` (the result depends only on bytes 0–99 and the length) **P**. `Integrity.legalPageSizeField_iff` **P**. Native headers in all 3 encodings **T** (3.54.1) | There is no theorem that `parseHeader?` accepts exactly SQLite's headers. A bad magic string or page size is `invalid` (`magic`, `pageSize`) in `File.verdict`. |
| Read and write versions, WAL = 2 (§1.3.3; c:76083–76112) | `parseHeader?`: write version ≠ 0, read version ∈ {1, 2}. `Header.writable` | **D** | **Stricter**: a write or read version of 0 is rejected, but stock checks only `>2` (`File.verdict`: `unsupported` `writeVersion`, `readVersion`). A write version above 2 is accepted, as stock accepts it (read-only, c:76083). A read version above 2 is SQLite-invalid (c:76086), and the reader matches (`invalid readVersion`). Read version 2 is accepted by `parseHeader?` and `parse?`, yet nothing consults the `-wal` file, so pages read through it can be stale. The VFS `FileView` admissions take `File.parse? source = some image` as their premise and so admit read version 2 with no WAL overlay: their claims hold only for a main file that is the coherent database (no WAL frames or hot journal pending). `TableLeaf.open?` and Integrity require version 1, so WAL mode is **unsupported** there (Integrity `walHeader`). |
| Reserved bytes, usable size ≥ 480 (§1.3.4; c:76145, c:76173) | `File.Header.reserved`, `usableSize`. Integrity: `Leaf.reservedTail`, the `Policy.reservedTail` knob | `Header.usableSize_add_reserved`, `Image.usablePage?_length` **P**. Integrity geometry **P** | Integrity supports reserved > 0 (the default policy ignores the tail, as stock does). `TableLeaf.open?`, the writer and the VFS interior selectors require reserved = 0, so reserved > 0 is **unsupported** there. |
| Payload fractions 64/32/32 (§1.3.5; c:76122) | Exact check in `parseHeader?` | **D** | SQLite-invalid otherwise (`invalid payloadFractions`). Matches stock. |
| Change counter, in-header size, version-valid-for (§1.3.6–1.3.7, §1.3.16; c:76055–76058, c:76162) | `File.Image.pageCount`, `physicalPageCount`, `Header.pageCountValid`. Integrity: `PhysicalSupported` | `parse?_descriptor_frame` **P** | **Stricter**: a file length that is not a whole number of pages is rejected, while stock rounds up (c:62318; `unsupported partialPage`). A header count above the physical count is SQLite-invalid too (`SQLITE_CORRUPT_BKPT` at c:76162 unless `writable_schema`), so that case matches stock (`invalid pageCount`). Integrity treats an invalid header count as **unsupported**. |
| Header space reserved for expansion, bytes 72–91 (§1.3.17) | `parseHeader?` requires zeros | **D** | Follows the documentation's "must be zero". **Stricter** than the implementation, which does not read these bytes in `lockBtree` (`unsupported reservedZone`). |
| Schema format 0–4, encoding 0–3 (§1.3.10, §1.3.13; c:148750–148795) | `parseHeader?` (`File/Defs.lean:91–96`): `TextEncoding.ofNat?` accepts 0–3 only, format above 4 rejected, encoding 0 rejected unless format is 0 | **D**. UTF-16LE/BE records **T** (3.54.1) | Schema format above 4 is SQLite "unsupported file format" (c:148794–148795), so SQLite-invalid; stock's open-time format check uses only the low byte (`(u8)`, c:148790), so a field above 4 whose low byte is 0–4 is **stricter** here (`File.verdict`: `invalid schemaFormat` and `unsupported schemaFormat`). Format 0 is accepted by `parseHeader?`; stock interprets it as format 1 (c:148791–148792); Integrity requires 1–4, so format 0 is **unsupported** there. **Stricter**: an encoding above 3 is rejected, while stock masks it with `& 3` (c:148755), and encoding 0 with a nonzero schema format is rejected, while stock then uses UTF-8 (c:148756, or skips the field entirely when it is 0, c:148750). `File.verdict` reports them as `unsupported` (`encoding`, `unspecifiedEncoding`). Integrity, `TableLeaf.open?` and the writer accept UTF-8 only, so UTF-16 is **unsupported** there. |
| Auto-vacuum and incremental vacuum, largest root (§1.3.12) | `Header.autoVacuum`. `parseHeader?` rejects incremental ≠ 0 with largest root 0. `parse?` (`File/Defs.lean:121–124`) rejects a largest root above the page count | **D** | Stricter than open only: stock opens a file with incremental ≠ 0 and largest root 0 and reports it in `integrity_check` (c:84019). `lockBtree` (c:76039–76211) does not compare the largest root with the page count at open, but `integrity_check` reports a largest root that disagrees with the roots (c:84008–84015). Both are SQLite-invalid in the legend's sense, and `File.verdict` reports them as `invalid` (`incrementalVacuum`, `largestRoot`). Auto-vacuum itself is accepted by `parse?` and by the VFS admissions; `TableLeaf.open?` and Integrity require it off (**unsupported** there). |
| Lock-byte page (§1.4; `PENDING_BYTE_PAGE` c:72295, `sqlite3PendingByte` c:24484) | `File.Header.lockPage`, `PageRole.lockByte`. Integrity: `PhysicalSupported.lockByte` | **D**. The VFS child selector rejects a child equal to `lockPage` | Integrity: any file reaching byte 2^30 is **unsupported**. A b-tree child on the lock page is SQLite-invalid, which the selector matches. |
| Freelist trunk and leaf pages (§1.5; `checkList` c:83496, `allocateBtreePage` c:79273, `freePage2` c:79595) | `File.FreelistTrunk`, `parseFreelistTrunk?`, `freelist?` (no duplicates, count must match) | **D** | **O** for proofs. `parse?` (`File/Defs.lean:121–124`) rejects a freelist count or trunk page number above the page count. That is an admission check, stricter than open: `lockBtree` (c:76039–76211) does not look at either field, and stock reports a bad trunk or count only when the list is used or in `integrity_check` (`checkList` c:83496–83560, "invalid page number" c:83450, "size is %u but should be %u" c:83554–83558). Both are SQLite-invalid in the legend's sense, and `File.verdict` reports them as `invalid` (`freelistTrunk`, `freelistCount`). Integrity, `TableLeaf.open?` and the writer require an empty freelist; a non-empty one is **unsupported**. No theorem relates `freelist?` to `checkList`. |
| Pointer-map pages (§1.8; `PTRMAP_*` c:72347–72351, `ptrmapPut` c:73814, `checkPtrmap` c:83467, "pointer map referenced" c:84062) | `File.pointerMapPage`, `isPointerMapPage`, `PointerKind`, `pointerEntry?` | `File.pointerMapPage_two` **P** (location only) | Entry semantics **O**. Auto-vacuum is **unsupported** in Integrity and `TableLeaf.open?`, but `parse?` accepts it, and the VFS selector (`InteriorChild/Defs.lean:24`) only refuses a child that is a pointer-map page (or the root or lock page); it does not read or check pointer-map entries. |
| B-tree page header and type byte (§1.6; `decodeFlags` c:74782, `btreeInitPage` c:74975) | Integrity: `Page`, `Leaf.Layout` for types 13 and 10 (`Page.interior` recognized). `TableLeaf.read?`: type 13 only, 512-byte page. VFS: `InteriorChild.selectChild?` and `MultiDivider.Interior.read?` for type 5, 512 bytes | `Integrity.Leaf.layoutOk_iff`, `pageOk_iff` **P**. `MultiDivider.Source.decoded_pointer_sources` (#5635) **P** | Type 2 (index interior) **O**. Integrity: interior pages **unsupported**. An unknown type byte is SQLite-invalid, and Integrity matches (`badPageType`). |
| Cell pointer array, cell content area (0 meaning 65536), fragmented bytes (§1.6; `btreeComputeFreeSpace` c:74845) | Integrity: `Leaf.Layout.pointers`, `.content`, `.disjoint`, `.fragments` | `cellsDisjointOk_iff`, `Leaf.layoutOk_iff` **P**. Fixtures **T** (3.46.1) | **Stricter**: the pointer array must end before the content area (documented in the integrity README). `TableLeaf.read?` requires a packed page with zero fragments, otherwise **unsupported** (undistinguished). Content 0 meaning 65536 is excluded by the size guard. |
| Freeblocks (§1.6) | `File.Freeblocks.read?`, `Chain`, `covers` | `Freeblocks.read_bounded_ordered`, `cover_order`, `cover_partition` **P** (standalone) | No page reader uses it. Integrity, `TableLeaf.read?` and the VFS selectors treat freeblocks as **unsupported**. |
| Table leaf cells (§1.6; `btreeParseCellPtr` c:74013) | `TableLeaf.cell?`. Integrity: `Cell`, `cellAt` | Integrity `Realizes.unique`, `checkFile_checked` **P/c** (the decoder is untrusted and checked). `ordered_chunk_reads_leaf_query` (#5657) **P/c** | Rowid order within a leaf: Integrity `Leaf.Layout.rowids` **P** (stock "Rowid out of order", c:83772). |
| Table interior cells and divider order | `MultiDivider.Interior.read?`, `.choose`, `selectMultipleChild?` | `parsed_multi_child_reads`, `read_rejects_unordered` and `Interior.ordinal_eq_iff_interval` (`MultiDivider/Ordinal`), `decoded_pointer_sources` **P** | One root-to-child step only. General descent and depth equality (stock "Child page depth differs", c:83804) **O**. Unordered dividers are SQLite-invalid, and `read_rejects_unordered` matches. |
| Index leaf and interior cells, index key order (§2.2 record sort order, §2.5 index representation; `sqlite3VdbeRecordCompare` c:92400) | Integrity: index leaf (type 10), `IndexOrdered`, `indexOrderOk` | `indexOrderOk_iff` **P** (integer and NULL keys only) | Index interior **O**. Non-integer keys, collations and DESC are **unsupported**. |
| Overflow pages and local payload (§1.7; c:76198–76201, `getOverflowPage` c:77764, `accessPayload` c:77882) | Integrity: `LeafKind.maxLocal` (table `U−35`, index `(U−12)·64/255−23`). `TableLeaf.cell?` caps payload at 477. `LeafWrite.Error.overflowPayload` | **D** | Chains, `minLocal` and the spill split **O**. Every spilled cell is **unsupported** (Integrity `overflowCell`). The writer refuses with a typed error. |
| Varint (§1.6, §2.1; `sqlite3GetVarint` c:38462) | `Formats.Sqlite.Varint.read?`, `readNat?`, `encode` | `Varint.read?_encode` (every `UInt64`), `encode_width_normal`, `read?_progress` **P**. Truncation **T** | Complete. Overlong encodings are accepted, as stock accepts them. |
| Record format, serial types 0–11 and ≥12 (§2.1; `sqlite3VdbeSerialTypeLen` c:91473, `sqlite3VdbeSerialGet` c:91564) | `Record.serialType` (10 and 11 → `.reserved`, rejected), `parse?`, `Column.value?`. `Record.Raw.decodeRaw?` | `Record.parse?_admission`, `parse?_layout`, `columnsAux?_truncated` **P**. Raw and decoded records **T** (3.54.1) | The document says types 10 and 11 never appear in a well-formed file (§2.1), so rejecting them follows the document. This is **Stricter** than the implementation: `sqlite3VdbeSerialGet` reads them as NULL (c:91570–91577). Integrity treats non-UTF-8 TEXT as **unsupported** (`rawText`), since stock stores it unchecked. |
| Text encodings (§1.3.13, §2.1) | `Record.decodeText?`, `decodeUnits?` | `decodeText?_materialize` **P**. All three encodings **T** (3.54.1) | Strict decoding in the projected reader. The raw reader keeps the bytes. |
| `sqlite_schema` (§2.6; `sqlite3InitCallback` c:148526) | Integrity: `SchemaRow`, `objects`, `Object.Agrees`, `CatalogValid`. `TableLeaf.open?`: one fixed row | `Integrity.catalogOk_iff` **P**, verdicts **P/c** (`Interpretation`). `WriteProfile.Catalogue.cataloguePage_read_schema` **P** | Internal objects, `sqlite_sequence` and `sqlite_stat*` **O**. A row that disagrees with its SQL is SQLite-invalid (matched). |
| Page ownership, each page used exactly once (`checkRef` "2nd reference" c:83454, "never used" c:84050–84058) | Integrity: `Ownership` (`(1 :: roots).Perm (range' 1 pageCount)`) | `ownershipOk_iff` **P** | Only single-leaf roots. VFS: no global no-sharing invariant; slot ownership is a caller premise (**A**). |
| Multi-page b-trees, whole-tree order | `PageDatabase.Table`, `Represents`, `BTree.Query.ReadModel` (abstract `BTreePages`) | `PageDatabase.Table.readModel_get`, `replays_frame` **P** | No theorem connects real page bytes to a tree of height above 1. **O**. |
| Writes (`fillInCell` c:79833, `balance_nonroot` c:81004, `sqlite3BtreeInsert` c:82168) | `File.WriteProfile.Image.encode`, `BTree.LeafWrite.layout`, `Checked` | `encode_parse_image`, `Checked.open_iff_fits`, `encode_eq_ok_iff_perm` **P**. `WrittenImage.encoded_image_fills` (#5638) **P/c**. Writer output passes native `integrity_check` **T** (3.54.1) | One profile: a fresh UTF-8 image of two 512-byte pages with one STRICT `sample` table in one packed leaf. Splits, freeblocks, overflow, freelist reuse and vacuum **O**. |

## 2. SQL and catalog variants

Two independent models exist. They share no definitions:

- **Integrity** (`Formats/Sqlite/Integrity`) checks decoded bytes against a
  restricted schema read through a trusted `Interpretation : String → Option
  Definition`. SQL outside that schema is **unsupported**.
- **D1–D3** (`Semantics/SQLite/Relational`) is a typed snapshot and catalog
  model with injected comparison and expression semantics. It is not tied to
  file bytes. The Track E and D4 bridges connect it to one caller-designated
  packed leaf.

| Variant (authority) | Integrity slice | D1–D3 relational model | Open |
| --- | --- | --- | --- |
| CREATE TABLE text → schema (`lang_createtable`; `sqlite3EndTable` c:129498) | **A**: `Interpretation`, a whitelist | **A**: `TableSchema` is given already resolved. The Lemon grammar accepts the syntax but builds no AST (`Grammar.Lemon…source_accepted_iff_grammar_derivation` **P**) | A proved DDL → schema reader. |
| Rowid tables, INTEGER PRIMARY KEY alias (`lang_createtable` §5) | `TableDef.rowidAlias` (stored NULL) **P** inside `check` | `TableOrganization.rowid`, `resolvesRowId`, `findColumn_eq_some_iff` **P** | The inline-DESC exception, rowid allocation and AUTOINCREMENT. |
| WITHOUT ROWID (`withoutrowid`; `fileformat2` §2.4; `convertToWithoutRowidTable` c:129219) | **Unsupported** | `TableOrganization.withoutRowid` **D**, PK NOT NULL | On-disk layout (index-b-tree tables, PK column suppression §2.4.1, §2.5.1) **O**. |
| STRICT (`stricttables`; `OP_TypeCheck` c:99714, "cannot store" c:99797) | **Unsupported** | `StrictType`, `ColumnType.strict_apply_eq_ok_iff`, `strict_result_accepted` **P**. A mismatch is the SQLite-invalid `AffinityError.datatype` | The STRICT `integrity_check` branch (README, c:147307). |
| Column affinity (`datatype3` §3.1; `sqlite3AffinityType` c:128492) | BLOB and INTEGER affinity only. TEXT in an INTEGER column is **unsupported** | `Affinity.ofDeclaredType` follows the §3.1 precedence **D**. `Affinity.apply_integer_eq_numeric` **P**. Numeric-text edge cases give `AffinityError.unsupported` | Comparison affinity (§4.2) **O**. |
| Collation (`datatype3` §7; `sqlite3AddCollateType` c:128786) | Non-BINARY is **unsupported**. Names compare with ASCII folding (`sqlite3_stricmp`) | Collation *names* only. Equality is injected (`keyEqual`) | BINARY, NOCASE and RTRIM definitions **O**. |
| Ordinary and UNIQUE indexes (`fileformat2` §2.5; `sqlite3CreateIndex` c:130802) | `IndexCountMatches`, `IndexMembership`, `UniqueHolds`, `FullSpec.indexCorresponds` **P** (integer and NULL keys) | `IndexDecl` **D**. Table UNIQUE through `uniqueKeys` | Index maintenance under writes. |
| Partial indexes (`partialindex`) | **Unsupported** (they also skip the count check in stock) | `IndexDecl.predicate` **D** | Semantics **O**. |
| Expression indexes and DESC (`expridx`) | **Unsupported** | `IndexTerm.expression`, `IndexColumn.descending` **D** | Semantics **O**. |
| Generated columns (`gencol`; `sqlite3AddGenerated` c:128819, `sqlite3ComputeGeneratedColumns` c:139617) | **Unsupported** | `GeneratedStorage`, `materialize_eq_some_iff`, `generationValid_iff` **P** (no chaining) | VIRTUAL columns' absence from records, recompute timing. Point select refuses them as **unsupported**. |
| CHECK (`lang_createtable` §3.7; `sqlite3AddCheckConstraint` c:128750) | **Unsupported** | `CheckTruth`, `rowChecks` (true or NULL passes) **P/c** (injected `evalCheck`) | Expression evaluation. |
| NOT NULL, DEFAULT | NOT NULL `NotNullHolds` **P** (a NaN REAL is **unsupported**) | NOT NULL **P**. DEFAULT **O** | Records shorter than the declaration (`ALTER TABLE ADD COLUMN`) are **unsupported** in Integrity. |
| Foreign keys (`foreignkeys`; `sqlite3FkLocateIndex` c:138024, `PRAGMA foreign_key_check` c:146863) | Single-column `ForeignKeysHold`, `foreignKeysHold_iff_inclusion` **P** | `ForeignKey.resolveParent`, `holds` (MATCH SIMPLE), `Snapshot.ForeignKeysValid` **D** | Actions, deferral, multi-column keys in Integrity, and the "foreign key mismatch" error. |
| Views, triggers | **Unsupported** | `ViewDecl`, `TriggerDecl` **D**. Point select refuses views | Execution **O**. |
| Virtual tables (`vtab`; `sqlite3VtabCallCreate` c:163378) | **Unsupported** | `Formats.Sqlite.VirtualTable` (Int64 rows): `finish_eq_reference`, `runChecked_eq_reference`, `Backed.query_correct` **P**/**P/c**. Native regression **T** | `xUpdate`, xCreate and xConnect DDL, shadow tables on disk. |

## 3. WAL, sidecar files, ATTACH, VFS and extensions

| Boundary (authority) | Library | Status |
| --- | --- | --- |
| WAL file: header, frames, checksums, salts, commit frames (`fileformat2` §4.1–4.5, `walformat` §1.2; `WAL_MAGIC` c:67363, `walChecksumBytes` c:67760, `walDecodeFrame` c:67904, `sqlite3WalFindFrame` c:70594, `walCheckpoint` c:69153) | Nothing. `File.parse?` accepts read version 2 but reads only the main file, and the VFS admissions built on it inherit that. Integrity and `TableLeaf.open?` treat WAL mode as **unsupported** | **O**. Every main-file and VFS claim above assumes no WAL content overrides the main file. |
| wal-index (`-shm`) (`walformat` §2; `unixShmMap` c:45760, `walIndexRecover` c:68294) | Nothing | **O** |
| Rollback journal, hot journals, super-journal (`fileformat2` §1.1, §3; `hasHotJournal` c:64155, `pager_playback` c:61831, `pager_delsuper` c:61542) | `SqliteVfs.TrackA.Write`: preimage write, journal sync, database write, sync, journal delete on one 2-page profile | `run_follows_schedule`, `database_write_requires_journal`, `journal_sync_failure` **P/c**. The journal header format, hot-journal rollback and super-journal are **O**. All claims assume no hot journal is present. |
| Other temp files (`tempfiles` §2.5–2.9) | Nothing | **O** |
| ATTACH, temp schema (`lang_attach`; `attachFunc` c:125944, the same-encoding check c:126087) | D2: one namespace. The VDBE `openRead` database number has no semantics | **O** |
| VFS (`vfs`, `c3ref/io_methods`; `struct sqlite3_io_methods` c:1175, `struct sqlite3_vfs` c:1834) | `Machine.SqliteVfs`: open, close, read with short-read zero fill, file size, write and truncate. `readOnly_lawful`, `readWrite_lawful`, `backing_trace_bounds` **P** for the in-memory backings. `Machine.SqliteRead`: one ELF `xRead` dispatch site **P/c**. `Machine.SqliteControl`: one `xFileControl` opcode | Handler laws are **A** for native VFSes. xSync durability, xLock and xUnlock, xCheckReservedLock, xShm*, xSectorSize and xDeviceCharacteristics are **O**. File lock states are **O**. |
| Extensions (`loadext`; `sqlite3_load_extension` c:144432) | D2 `FunctionDecl` registry only | **O**. Every claim assumes no loaded extension changes collations, functions or VFS. |

## 4. Definition and dependency map

Edges are `public import`s read from the modules on the snapshot. `A ─▶ B`
and `B ◀─ A` both mean that B imports A. Proof modules (`Silmaril/Proofs/…`) are
omitted, and so are imports that only pass through.

```
Formats.Sqlite.Defs ─▶ File.Defs ─▶ Varint.Defs ─▶ Record.Defs
   │                      │              │              ├─▶ Integrity.Layout.Defs (Realizes, checkFile)
   │                      │              │              └─▶ TableLeaf.Defs ◀─ IntTable.Defs, BTree.Query.ReadModel.Defs
   │                      │              └─▶ BTree.LeafWrite.Defs ◀─ File.Write.Defs
   │                      │                     └─▶ File.WriteProfile.Defs ◀─ Record.Write, WriteProfile.Defs
   │                      └─▶ (Freeblocks, Header.Frame, Thms)
   └─▶ Integrity.Model ─▶ Physical ─▶ Catalog ─▶ Rows ─▶ Index ─▶ Check ─▶ Layout ─▶ Decoder
                                                     └─▶ ForeignKey ◀─ Semantics.Relational.Database

Machine.SqliteVfs.Defs ─▶ PageRead.Defs ─▶ FileView (+ Formats.Sqlite.File.Defs)
   FileView.VdbeLeaf ◀─ Formats.Sqlite.TableLeaf.Defs, Formats.Sqlite.Vdbe.Defs
   Admission.Frontend ◀─ Formats.Sqlite.Shell.Defs, FileView.VdbeLeaf
   Admission.InteriorChild(.MultiDivider(.Source)) ◀─ Varint.Defs, PageRead.Defs
   Admission.Frontend.OrderedChunks ◀─ ReadSplit.Fragments.ReferenceSnapshot.AgreeingViews
   Admission.WrittenImage ◀─ Formats.Sqlite.File.WriteProfile.Defs
   TrackA.Write ◀─ File.WriteProfile, TableLeaf, PageRead, Semantics.TrackA.Interaction.UB

Formats.Sqlite.PageDatabase ◀─ Semantics.BTreePages.Trace, Semantics.Relational.Table, BTree.Query.ReadModel
Semantics.SQLite.Relational: Value ─▶ Affinity ─▶ Schema ─▶ Table ─▶ Catalog ─▶ Executor.Catalog (D3)
Machine.SQLite.Relational.Bridge ◀─ Machine.SQLite.TrackA.Read.Adapter, Executor.Catalog
Machine.SQLite.BTree ◀─ TrackB.Read.Interaction, Relational.Bridge, Semantics.BTreePages.Trace
```

Observations about the map:

1. The integrity slice and the VFS admission layers share only
   `File.Defs`, `Varint` and `Record`. Integrity's `Realizes` does not use
   `TableLeaf.read?` or `PageDatabase.Represents`, and the VFS interior
   selectors do not use Integrity's `Leaf.Layout`. As a result, the integrity
   trichotomy says nothing about the pages the VFS reads, and no VFS theorem
   says anything about integrity.
2. `Semantics.SQLite.Relational` (D1–D3) and `Integrity` model schemas
   independently: `TableSchema` versus `TableDef`/`IndexDef`. Neither
   imports the other.
3. `Formats.Sqlite.File.parse?` is the header authority for `TableLeaf.open?`,
   the writer and the VFS `FileView` admissions. `File.verdict` separates its
   rejections (§1).
   Integrity does not call it: `Realizes` reads the header fields itself.
   `Integrity/FileHeader` proves that the two header readers agree on every
   file both accept, and that a supported database has the same page count in
   both. It also proves that a file whose realizing database passes Integrity
   is never `invalid` in `File.verdict`.

## 5. Proved and open scope

What a reviewer can rely on today:

- **Integrity trichotomy:** for decoded databases of single-leaf objects, with
  no overflow, freelist, WAL, auto-vacuum or UTF-16, under the restricted
  schema, `check` is exact against `QuickSpec` and `FullSpec`. `checkFile`
  transfers the verdict to every file that realizes the database. This is
  **P**, relative to `Interpretation` (**A**).
- **Byte codecs:** the varint and record codecs, framing, raw and decoded
  values, and the 9-byte maximum are **P**.
- **VFS reads:** reads of whole pages, of two ordered chunks, of one table
  interior step and of a freshly written 2-page image are **P/c**, given
  handler laws and slot ownership. They are about the main-file bytes only:
  they assume a coherent base file with no WAL frames or hot journal pending,
  since `File.parse?` admits read version 2. One rollback-journal commit schedule is
  also **P/c**.
- **D1–D3 typed catalog:** STRICT acceptance, generated-column
  materialization, rowid alias resolution and point-select soundness and
  completeness are **P**/**P/c**.
- **File verdicts:** `File.verdict` gives every file that `parse?` rejects
  either an `invalid` reason or an `unsupported` reason. An `invalid` reason
  is a stock check that rejects the file. An `unsupported` reason is either a
  check stricter than stock or a file shorter than the header. Three things are
  **P**: the conditions characterize `parse?` exactly, an invalid condition
  takes precedence, and a header-long `unsupported` file meets no invalid
  condition. The stock side of each reason is cited, not proved. Synthetic
  headers in `Verdict/Checks.lean` exercise every reason except `pageLimit`.
  Integrity's header agrees with `parse?`'s on files both accept, and a
  database that passes Integrity is never `invalid` in `File.verdict`. Both
  are **P** (`Integrity/FileHeader/Thms.lean`). Both readers agree on the six
  stock-written Integrity fixtures (`#guard`).

Open, roughly in order of how much they would unlock:

1. Multi-level b-tree descent over real bytes, with depth and key-range
   invariants, for tables and indexes (type 2).
2. Overflow chains and `minLocal` spill, which also needs ownership across
   overflow pages.
3. Freelist trunk and leaf semantics, and ownership of the full page set
   (stock "never used" over free pages).
4. WITHOUT ROWID records and suppression of redundant key columns.
5. A proved DDL reader that replaces `Interpretation` for a stated SQL subset,
   shared by Integrity and D2.
6. WAL and `-shm` (frame visibility and checksums), and hot-journal rollback.
   Until then every claim is about a quiescent rollback-mode file.
7. ATTACH, extensions and full VFS locking stay out of scope.

## 6. Audit commands

```sh
(cd corpus/sqlite && sha256sum -c upstream.sha256)
curl -fsSO https://sqlite.org/2026/sqlite-doc-3540100.zip
python3 -I -c 'import hashlib,sys;print(hashlib.sha3_256(open(sys.argv[1],"rb").read()).hexdigest())' sqlite-doc-3540100.zip
# expect 6ea5c0eff56c7fb305ca85e820070eacd96da44ae9edfb04d4c82d909540297b
unzip -q sqlite-doc-3540100.zip && (cd sqlite-doc-3540100 && sha256sum fileformat2.html walformat.html wal.html \
  lang_createtable.html withoutrowid.html stricttables.html datatype3.html partialindex.html expridx.html \
  gencol.html foreignkeys.html lang_attach.html tempfiles.html vfs.html c3ref/io_methods.html loadext.html vtab.html)
# No hits at the snapshot; policy.toml lists no SQLite axiom exception.
grep -rnE '\bsorry\b|native_decide|^\s*(private |protected )?axiom\b' --include='*.lean' \
  Silmaril/Formats/Sqlite Silmaril/Machine/SqliteVfs Silmaril/Containers/SqliteVfs \
  Silmaril/Machine/SqliteRead Silmaril/Machine/SqliteControl Silmaril/Machine/SqliteMutex \
  Silmaril/Semantics/SQLite Silmaril/Semantics/Relational Silmaril/Semantics/BTreePages \
  Silmaril/Machine/SQLite \
  Silmaril/Proofs/Formats/Sqlite Silmaril/Proofs/Machine/SqliteVfs \
  Silmaril/Proofs/Containers/SqliteVfs Silmaril/Proofs/Machine/SqliteRead \
  Silmaril/Proofs/Machine/SqliteControl Silmaril/Proofs/Machine/SqliteMutex \
  Silmaril/Proofs/Semantics/SQLite Silmaril/Proofs/Semantics/Relational \
  Silmaril/Proofs/Semantics/BTreePages Silmaril/Proofs/Machine/SQLite
make check CHECK_TARGETS="sqlite_file_format_compatibility +Silmaril.Formats.Sqlite.Integrity.Check.Thms"
```
