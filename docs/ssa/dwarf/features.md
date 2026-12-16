# DWARF 4 and 5 feature review

Use this map with the [topic guides](README.md) and
[errata inventory](errata.md). The review distinguishes implemented
profiles, proof assumptions and work still open in the standards.

## What a successful check means

This review uses the public [Lean tree at e8f2fb420c](https://github.com/hiloopai/silmaril-lean/tree/e8f2fb420c248dd15d640096e6890dc51241a256/Silmaril/Dwarf).
Consult the topic guides for additions after that revision.
DWARF 5 §1.3.12 allows producers to describe different subsets of
the same program. An absent optional description can be valid DWARF
and still fail a compiler's requirement to recover a particular value.
A rejected input may use a standard feature outside a reader's profile.

1. **Representation.** Does the bounded byte slice satisfy the grammar
   of this version? Check the actual reference coordinate, required
   format, permitted form and target kind. A cursor in bounds can point
   inside an unrelated record.
2. **Interpretation.** Which rows, entries, locations or rules do those
   bytes describe? A checked projection may discard fields. Agreement
   on that projection alone gives no guarantee for the discarded fields.
3. **Truth.** Compare the result with independent evidence for the
   same instruction, object and activation. A compiler IR specification
   must say which states and facts require coverage. Reusing decoded
   data for the expected value makes the comparison circular.
4. **Production.** A field roundtrip prevents truncation and preserves
   the suffix. A producer of a section must also satisfy its grammar,
   fix up links, handle relocations and establish the intended meaning.

## Released profiles and remaining standard work

The columns cross-reference the two editions. The tests are reproducible
examples for a subset of each row. The last column includes optional
features of the **standard** as well as missing proofs. No row certifies
an entire chapter.

| DWARF 4 | DWARF 5 | Public contract and tests | Still needed |
| --- | --- | --- | --- |
| §§7.2, 7.4, 7.6, 7.25–7.26 | §§7.2, 7.4, 7.6, 7.30–7.31, 7.34 | [Wire](wire.md) and [Tables](tables.md) check bounded fields, both byte orders, tagged offsets and contribution framing. [Writer examples](../../../examples/dwarf/Wire.lean) cover range checks and [shortest LEB](wire.md#validate-compact-leb128-output). [Mixed-unit test](tables.sh) checks indexed PCs against symbols. | Complete section writers, relocation and link correctness at arbitrary alignment. Format agreement for all references of a CU. Segmented targets (§2.12), wider values and address widths beyond the chosen profile. |
| §§2.1–2.3, 3.1–3.2, 7.5 | Same, plus §7.26 | [Info](info.md) checks unit headers, forest shape, standard classes, exact form payloads, unique reference targets and string sources. [Traversal](../../../Silmaril/Dwarf/Info/Traversal/Thms.lean) identifies all abbreviation tables and DIE starts from zero. [Framing](framing.md) and [Packed](packed.md) support bounded prefix queries. [Compiler tests](../../../tests/dwarf/info.sh) compare a limited function signature. [Payload tests](../../../tests/dwarf/payload.py) compare positions and forms with readelf. | Independent form-table review, legal targets and sibling semantics, tag-specific requirements, imported units, declaration cycles and decoder completeness. |
| §§2.4–2.6, 2.16–2.19, 7.7, 7.24 | §§2.4–2.6, 2.16–2.19, 7.7, 7.25, 7.27–7.29 | [Location](location.md) covers expression and list subsets, simultaneous copies, gaps, pieces and scope comparison at every PC. [Packed location lists](location-lists.md) add exact bytes and start boundaries under uniform framing. [Pieces](location-pieces.md) combine a branching generic prefix and typed integer suffix per fragment. [Compiler tests](../../../tests/dwarf/location_compilers.py) check selected states. | General interleaving of control flow with typed and composite operations, procedures, address spaces, nested entry state, implicit pointers, TLS, dynamic attributes and non-integer typed values. Range-list byte grammar, independent v5 list headers and list starts outside packed prefixes. |
| §§2.7–2.15, 2.20, 2.22, 3.3–3.7, 4 | §§2.7–2.15, 2.20, 2.22, 3.3–3.9, 4 | [Bindings](bindings.md) checks concrete local identity, acyclic origin chains, nearest providers, active scopes, inline ancestry and [v5 transfers](bindings.md#call-time-targets-and-arguments) including ordered arguments and indirect targets. [Call data](bindings.md#call-site-pointees) checks selected pointees. [Function slices](bindings.md#complete-function-slices) enumerate candidates under a pinned DIE. [Globals](bindings.md#file-scope-definitions-and-declarations) checks direct CU children against required storage. [Constants](bindings.md#concrete-constants) checks concrete numeric and block values at a snapshot. The [section client](../../../examples/dwarf/Bindings.lean) tests lists, gaps and missing evidence. [Trace](bindings.md#checking-a-trace) checks selected PCs, inline calls, source lines and local copies. | Complete declarations, composite pointees, dynamic callee associations, nested globals, labels, with/try/catch scopes, common blocks, namelists, object lifetime and proof that the producer described every required entity. |
| §§2.21, 5, 7.8–7.18, 7.27 | §§2.21, 2.23–2.24, 5, 7.8–7.18, 7.20, 7.32 | [Types](types.md) compares selected decoded layouts and a larger normalized graph with compiler facts. [Layout](type-layout.md) extracts fixed bases, members, arrays and v5 alignment. [Closure](type-closure.md) discovers and compares all reachable storage nodes of unordered roots. [Signatures](type-signatures.md) checks a static type stream, digest suffix and declaration link. [C probe](types.c) checks field layout. | Broader DIE-to-graph translation, general signature coverage and independent MD5 correctness, all value vocabularies, variants, virtual bases, dynamic bounds and language/ABI rules. |
| §§6.1.1, 7.19 | §§6.1.1, 7.19, 7.33 | [Names](name-index.md) proves bounded public-set and name-index grammars. Checks cover local and foreign units, nearest indexed ancestry, CU type hashes, Unicode 9 hashing and DIE linkage. [Inventory](name-coverage.md) detects omissions and extras relative to independent keys or effective facts. [Producer comparisons](name-index.py). | V4 qualified member names, complete fact extraction including inherited attributes and variable operators, language-dependent deduplication, other augmentations and a name-index writer. |
| §§6.1.2, 7.20 | §§6.1.2, 7.21 | Added after the baseline. [Aranges](aranges.md) proves the flat and segmented v2 grammar, exact set and section consumption and candidate CU lookup relative to supplied inventories. [Linked fixtures](aranges.py). | Segment translation, v4 type-unit owners, independent program-wide coverage and a writer. DIE range lists have a different grammar. |
| §§6.2, 7.21 | §§6.2, 7.22 | [Line](line.md) relates decoding to a matrix and lookup to a supplied source relation. CU/file witnesses, metadata and standalone split strings are supported. [Row comparison](../../../tests/dwarf/line_oracle.py). | Unknown instructions, segmented addressing, vendor metadata semantics, complete path and package resolution. Source truth needs independent observations. |
| §§6.3, 7.22 | §§6.3, 7.23 | [Macros](macros.md) proves a section grammar, including v5 opcode tables, and checks ordered imports, file nesting and last writes. CU, standalone DWO and paired supplementary operands have distinct domains. [History tests](../../../Silmaril/Dwarf/Macros/HistoryChecks.lean). | Auxiliary package integration, further peer imports and file/identifier domains. Vendor operands are opaque. A script witness is needed for actual directives. Replacement expansion and source-language preprocessing are external. |
| §§6.4, 7.23 | §§6.4, 7.24 | [Frame](frame.md) checks CIE and FDE bytes, expressions and recorded calls. [Range](../../../Silmaril/Dwarf/Frame/Range/Thms.lean) checks caller recovery throughout a selected extent. [ELF leaf](frame-elf.md) adds a separate ABI profile. | General expression semantics, register layouts, end-of-unwind behavior and calls beyond the modeled leaf. No guarantee for other paths or hardware. |
| §7.3 | §§3.1, 7.3 | [Package](package.md) checks v5 whole indexes, required cells, probes, partition bounds, translated references, selected skeleton inheritance and primary signatures. [Package tests](../../../Silmaril/Dwarf/Package/Tests.lean). | Consumers must interpret auxiliary data within its partition. Object discovery, identity authenticity, supplementary checksums, relocation and other index versions are external. |

### Pinned release evidence

Each theorem and test link below names the public merge commit.
Read the hypotheses before applying a result to a compiler.

| Release | Contract and test | Scope of the conclusion |
| --- | --- | --- |
| [#12947](https://github.com/hiloopai/silmaril-lean/pull/12947) | [`Correct.throughout`](https://github.com/hiloopai/silmaril-lean/blob/e5fb64435492fa2503adf9ac9f6e744cacc2db7b/Silmaril/Dwarf/Frame/Leaf/Thms.lean) · [Test](https://github.com/hiloopai/silmaril-lean/blob/e5fb64435492fa2503adf9ac9f6e744cacc2db7b/Silmaril/Dwarf/Frame/Eh/Tests.lean) | One chain of model steps through return. Interior instruction bytes share the reachable pre-state. |
| [#12953](https://github.com/hiloopai/silmaril-lean/pull/12953) | [`validate_sound`](https://github.com/hiloopai/silmaril-lean/blob/64849f2a4f543086259dcf0eb42b10a8283ac360/Silmaril/Dwarf/Bindings/Trace/Thms.lean) · [Test](https://github.com/hiloopai/silmaril-lean/blob/64849f2a4f543086259dcf0eb42b10a8283ac360/Silmaril/Dwarf/Bindings/Trace/Examples.lean) | Independent inline identities, call coordinates and synchronized storage at the supplied samples. Unsampled PCs remain unchecked. |
| [#12954](https://github.com/hiloopai/silmaril-lean/pull/12954) | [`readSections_sound`](https://github.com/hiloopai/silmaril-lean/blob/7a2b0b1b33a46fd1ef8401216cd7cc50f3e6da7c/Silmaril/Dwarf/Package/Catalog/Thms.lean) · [Test](https://github.com/hiloopai/silmaril-lean/blob/7a2b0b1b33a46fd1ef8401216cd7cc50f3e6da7c/Silmaril/Dwarf/Package/Tests.lean) | Physical section identity and checked references in the dense partition profile. Shared auxiliary spans must coincide exactly. |
| [#12957](https://github.com/hiloopai/silmaril-lean/pull/12957) | [`checkHistory_sound`](https://github.com/hiloopai/silmaril-lean/blob/3e724063f0ef733b2bcddb348daf353827c965da/Silmaril/Dwarf/Macros/Thms.lean) · [Test](https://github.com/hiloopai/silmaril-lean/blob/3e724063f0ef733b2bcddb348daf353827c965da/Silmaril/Dwarf/Macros/HistoryChecks.lean) | Correctness relative to witnessed file reads and an independent action script. |
| [#12963](https://github.com/hiloopai/silmaril-lean/pull/12963) | [`verifyFacts_sound`](https://github.com/hiloopai/silmaril-lean/blob/84733999b315ececa9decde3909efe04f8a72144/Silmaril/Dwarf/Names/Inventory/Thms.lean) · [Test](https://github.com/hiloopai/silmaril-lean/blob/84733999b315ececa9decde3909efe04f8a72144/Silmaril/Dwarf/Names/Inventory/Tests.lean) | Exact linked lookup across selected contributions for the supplied facts. Repeated copies of one key count once. |
| [#12970](https://github.com/hiloopai/silmaril-lean/pull/12970) | [`probe_strict`](https://github.com/hiloopai/silmaril-lean/blob/3ff5b213b6d3b2df310ba7ba27db870472aada49/Silmaril/Dwarf/Info/Packed/Thms.lean) · [Test](https://github.com/hiloopai/silmaril-lean/blob/3ff5b213b6d3b2df310ba7ba27db870472aada49/Silmaril/Dwarf/Info/Packed/DenseTests.lean) | A bounded little-endian query from a reached checkpoint. Agreement with strict records requires a complete traversal of the same input. |

Strict Info traversal partitions complete supported sections from byte
zero. A restartable framing prefix can retain opaque vendor attribute
numbers with known forms. It does not classify them, certify the unread
suffix, or supply a strict unit. A large input or a late successful
lookup changes none of these obligations.

### Select the right header

Read a version wherever the section grammar supplies one. Use the
contribution format for the offset width and the target address size
for addresses. In particular, 64-bit machine code often uses DWARF32.

* Check info and line versions separately. A v4 type unit has its
  own `.debug_types` contribution. V5 moves it to `.debug_info`.
  Neither the abbreviation stream nor the string pool has its own
  version field.
* Both editions use v2 address-range sets and v4 CIEs. A v4 public
  name or type set has version 2. A v5 name index has version 5.
  The FDE identifies a CIE instead of declaring a version.
* V4 location, range and macro streams are unversioned. V5 address,
  string-offset and list tables, macro units, supplementary-file
  headers and package indexes each have a version 5 encoding.
  The last three use different framing from an initial length.
* For a package, select the cell and preserve its origin. A
  contribution-relative offset, a section offset, a CU-relative
  reference and an index into an array use different coordinates.

The section-version summaries in v4 Appendix F and v5 Appendix G
are informative. Use the corresponding chapter 6 or 7 grammar
when deciding what to read.

### Expression and unwind obligations

In §§2.5–2.6 distinguish a stack value, a register location, a memory
address and an unavailable piece. The local tree decoder implements
only the operators in the [opcode inventory](location.md#byte-coverage).
Its final stack restriction, expression size cap and integer widths
are profile choices. For a generic scalar local,
[Control](location-control.md) validates instruction boundaries for
every branch, even unreachable ones. It relates successful evaluation
to finite stack execution and checks agreement with an independent
observation. Running out of fuel leaves termination unresolved.
It handles signed arithmetic faults explicitly. In [conditional pieces](location-pieces.md),
branches cannot cross fragments or enter the typed suffix.

The scalar frame interpreter accepts stack copy and drop operations
and requires eager register and word reads. Extending the other
evaluators requires separate proofs for branch targets, termination,
arithmetic faults and typed stack effects.

Under §6.4.2, start a CFA expression with an empty stack and a
register expression with the CFA. Load through the result of
`DW_CFA_expression`. Use the result of `DW_CFA_val_expression`
directly. The restrictions on references into other debug sections,
object context and recursive CFA evaluation apply even to blocks on
unrequested columns. Checking recovery at a PC exercises only the
requested rules. The [static CFI check](frame.md#instruction-grammar-and-static-expression-checks)
examines every decoded block, including overwritten rules and unused
CIEs. It checks the combined prohibition list for both editions and
admits only a nonempty, bounded, straight-line scalar subset.
This syntax check works in both byte orders. Scalar recovery is
little-endian. Hand-built IR needs a separate admission check.
Under §6.4.4 an undefined return column can end unwinding. A
recovered return address need not identify the call site.
For a call that resumes immediately after the instruction,
[recorded call validation](frame.md#check-a-recorded-call) checks
the target, return column and return address against an independent
instruction address, length and ABI. The
[compiler harness](../../../tests/dwarf/frame_compilers.sh) exercises
this profile.

The [ELF extension](frame-elf.md) reads a restricted little-endian
`.eh_frame` slice with a canonical v1 `zR` CIE and signed 32-bit
PC-relative starts. It seeds selected SysV AMD64 preserved registers.
Standard `.debug_frame` uses its own CIE links and defaults.
Exception dispatch and `.eh_frame_hdr` searches are outside the check.

The [joint checker](validation.md) compares every selected local copy
and the requested caller columns on the same snapshot. Its default
unwind evaluator excludes expressions. The
[mutation tests](../../../Silmaril/Dwarf/Validation/Tests.lean) change
machine and reference inputs separately. Correctness throughout an
execution additionally needs complete independent state coverage or
a proved invariant.

### Compatibility choices

V4 type units, public tables and legacy lists belong to the v4 standard.
V5 split units, packages, supplementary objects and segmented
addressing are standard features even where support is partial.
Keep the following options separate from those obligations.

* Info's three GNU flags, the LLVM0700 name-index projection and
  Bindings' conventions for file zero and register-valued call
  targets have explicit opt-ins.
* GNU v4 split units, location views, GNU macro and public-name
  variants and platform `.eh_frame` encodings have separate semantics.
* Legacy CIE version 1 or 3 header compatibility requires an external
  target width. It does not establish DWARF 2/3 conformance.
* The caller supplies decompressed and relocated section bytes.
  ELF, Mach-O and Wasm container rules are separate from DWARF.
  Unaligned address and section-offset relocation remains a standard
  toolchain obligation (v4 §7.25, v5 §7.30).

## Information and meaning

The following work map uses DWARF 5 section numbers. A topic names
the place to extend the contract, even if the feature is still open.

| Sections | Validation obligation | Topic |
| --- | --- | --- |
| 1.1–1.7 | Distinguish normative rules, history and examples. Select the version of each table separately. | All readers |
| 2.1–2.3 | Check tree structure, attribute classes, target boundaries, sibling links and references. | Info |
| 2.4–2.6, 2.12, 2.16 | Evaluate expressions and recover values or locations from the selected state. Track unavailable pieces and address spaces. | Location |
| 2.7–2.11, 2.13 | Relate declared entities to definitions, access rules, artificial entities and dispatch. | Types, Bindings, Info |
| 2.14–2.15, 2.20, 2.22 | Resolve names, descriptions, linkage and declaration coordinates. | Info, Bindings, Line |
| 2.17–2.19 | Check entry PCs, ranges, bases and dynamic attribute values. | Location, Bindings |
| 2.21, 2.23–2.24 | Match object size, templates and alignment to the compiler's type graph and ABI. | Types |
| 3.1–3.2 | Identify the unit and imported declarations in the correct object. | Info, Package |
| 3.3–3.5, 3.9 | Resolve concrete and inlined subprograms, scopes, call targets and parameters. | Bindings |
| 3.6–3.8 | Labels, with statements and exception scopes. | Bindings |
| 4.1–4.3 | Recover parameters, variables and constants. Relate common blocks and namelists to objects. | Bindings, Location |
| 5.1–5.5, 5.7, 5.9–5.10 | Compare scalar, modified, array, aggregate, enumeration and callable types. Include unknown and incomplete types. | Types |
| 5.6, 5.8, 5.11–5.18 | Coarrays, conditions, strings, sets, subranges, member pointers, files, dynamic properties and template aliases. | Types, Location |
| 6.1–6.4 | Validate indexed units and names, PC-to-source rows, preprocessing events and caller recovery. | Names, Line, Macros, Frame |

## Representation

| Sections | Validation obligation | Topic |
| --- | --- | --- |
| 7.1–7.2, 7.4, 7.6 | Reject unknown encodings, check widths, reserved lengths and variable-length fields. | Wire and each consumer |
| 7.3.1–4 | Relocations, partitions and linking. Keep object identity explicit. | Object adapters, Info |
| 7.3.5–6 | Select package cells, match skeletons and signatures and check supplementary objects. | Package, Info |
| 7.5 | Unit headers, DIEs, abbreviations, forms and class constraints. | Info |
| 7.7, 7.25, 7.27–7.29 | Operation encodings, address tables and range/location lists. | Location |
| 7.8–7.18, 7.20, 7.31 | Attribute vocabularies, address and calling conventions, language, discriminants and integer representations. | Info, Types, Bindings |
| 7.19, 7.21, 7.33 | Index attributes, addresses and name hashing. | Names |
| 7.22–7.24 | Line, macro and unwind instructions. | Line, Macros, Frame |
| 7.26 | Indexed string offsets and base ownership. | Info |
| 7.30, 7.34 | Unaligned production and relocation, and contiguous tables. | Wire, object adapters, Tables |
| 7.32 | Compute and check type signatures. | Types, Package |

Appendices A and B help cross-check attribute applicability and
section relationships. C and D provide encoding and interpretation
examples. E and F discuss reducing duplication and split files.
G helps select section versions. A–G are informative. H is licensing
material. No examples or tables from the standards are bundled.

## Order of work

1. Connect [address-table candidates](aranges.md) to independent code
   and data coverage. Keep DIE range lists and indexed list starts
   in the Location topic.
2. Carry checked package origins into auxiliary line, macro and
   location consumers. Test contribution-relative offsets and
   skeleton-owned versus split-owned attributes independently.
3. Extend expression and type profiles and check tag-specific
   constraints. Derive effective name requirements from complete
   compiler evidence, including location operators and inheritance.
4. Extend sampled bindings and leaf recovery to independently
   specified execution paths. Separate unexplained absence, unsupported
   input, malformed input and disagreement on a value.
5. Prove section production, relocation and readback against the same
   semantic obligations. Test linked and split DWARF 4/5 output and
   explicit extensions without conflating these profiles.
