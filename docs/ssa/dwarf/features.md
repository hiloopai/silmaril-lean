# DWARF 4 and 5 feature review

Use this map with the [topic guides](README.md) and
[errata inventory](errata.md). The review distinguishes implemented
profiles, proof assumptions and work still open in the standards.

## What a successful check means

This review uses the public [Lean tree at 59d77f8b82](https://github.com/hiloopai/silmaril-lean/tree/59d77f8b82903c3ba463cecd66fe9d34dd79bd6e/Silmaril/Dwarf).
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
| §§2.1–2.3, 3.1–3.2, 7.5 | Same, plus §7.26 | [Info](info.md) checks unit headers, forest shape, standard classes, exact form payloads, unique reference targets and string sources. [Compiler tests](../../../tests/dwarf/info.sh) compare a limited function signature. [Payload tests](../../../tests/dwarf/payload.py) compare positions and forms with readelf. | Abbreviation table start identity, independent form-table review, legal targets and sibling semantics, tag-specific requirements, imported units, declaration cycles and decoder completeness. |
| §§2.4–2.6, 2.16–2.19, 7.7, 7.24 | §§2.4–2.6, 2.16–2.19, 7.7, 7.25, 7.27–7.29 | [Location](location.md) covers expression and list subsets, simultaneous copies, gaps, pieces and scope comparison at every PC. [Packed location lists](location-lists.md) add exact bytes and start boundaries under uniform framing. [Compiler tests](../../../tests/dwarf/location_compilers.py) check selected states. | Combining general control flow with typed and composite descriptions, procedures, address spaces, nested entry state, implicit pointers, TLS, dynamic attributes and non-integer typed values. Range-list byte grammar, independent v5 list headers and list starts outside packed prefixes. |
| §§2.7–2.15, 2.20, 2.22, 3.3–3.7, 4 | §§2.7–2.15, 2.20, 2.22, 3.3–3.9, 4 | [Bindings](bindings.md) checks concrete local identity, acyclic origin chains, nearest providers, active scopes, inline ancestry and [v5 transfers](bindings.md#call-time-targets-and-arguments) including ordered arguments and indirect targets. [Call data](bindings.md#call-site-pointees) checks selected pointees. [Function slices](bindings.md#complete-function-slices) enumerate candidates under a pinned DIE. [Globals](bindings.md#file-scope-definitions-and-declarations) checks direct CU children against required storage. [Constants](bindings.md#concrete-constants) checks concrete numeric and block values at a snapshot. The [section client](../../../examples/dwarf/Bindings.lean) tests lists, gaps and missing evidence. | Complete declarations, composite pointees, dynamic callee associations, nested globals, labels, with/try/catch scopes, common blocks, namelists, object lifetime and proof that the producer described every required entity. |
| §§2.21, 5, 7.8–7.18, 7.27 | §§2.21, 2.23–2.24, 5, 7.8–7.18, 7.20, 7.32 | [Types](types.md) compares selected decoded layouts and a larger normalized graph with compiler facts. [Layout](type-layout.md) extracts fixed bases, members, arrays and v5 alignment. [Signatures](type-signatures.md) checks a static type stream, digest suffix and declaration link. [C probe](types.c) checks field layout. | Broader DIE-to-graph translation, general signature coverage and independent MD5 correctness, all value vocabularies, variants, virtual bases, dynamic bounds and language/ABI rules. |
| §§6.1, 7.19–7.20 | §§6.1, 7.19, 7.21, 7.33 | [Names](names.md) checks projected symbols and address ranges as sets. [Fixtures](../../../tests/dwarf/names.sh) exercise v2 public tables and v5 name indexes. | Since the review, [Index and Links](name-index.md) add bounded name grammars, multiple CUs and TUs, checked ancestry, type hashes, Unicode 9 folding and DIE linkage. Required-name coverage and address-table grammar remain open. |
| §§6.2, 7.21 | §§6.2, 7.22 | [Line](line.md) relates decoding to a grammar, execution to a matrix and lookup to a supplied source relation. [LLVM comparison](../../../tests/dwarf/line_oracle.py) checks rows. | Full file metadata, split strings, extension skipping, path resolution and independent CU/file linkage. A second decoder cannot establish source truth. |
| §§6.3, 7.22 | §§6.3, 7.23 | [Macros](macros.md) checks import expansion, file nesting and exact event agreement. [Fixtures](../../../tests/dwarf/macros.sh) exercise producer histories. | Byte grammar, v5 operand tables, indexed and supplementary operands, split file indexes and actual directive semantics. |
| §§6.4, 7.23 | §§6.4, 7.24 | [Frame](frame.md) links CIEs and FDEs, proves header and instruction encodings, checks all expression blocks and validates recorded calls. [Expression tests](../../../Silmaril/Dwarf/Frame/Scalar/Tests.lean) cover the three expression rules. | Independent DW_OP table verification, broader expression semantics, arbitrary register layouts, ABI defaults, interpreting the end of unwinding and proving which machine instruction initiated a call. |
| §7.3 | §§3.1, 7.3 | [Package](package.md) checks selected cells and probes. [Tests](../../../tests/dwarf/package.sh) compare original and packaged bytes. Info pairs supplied split and supplementary identities. | Required columns, overlap and global probe validity, partition-relative reference translation, skeleton inheritance, object discovery and checksum verification. |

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
It handles signed arithmetic faults explicitly. Branch support here
is specific to the generic local evaluator.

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

1. Prove primitive and compound readers against independent grammars.
   Check contribution boundaries, exact consumption and error cases.
2. Join decoded references to unique targets. Carry object, section,
   unit and contribution origin through every conversion of coordinates.
3. Connect resolved rows, types, bindings and frame rules to independent
   compiler and execution observations. Keep format failures separate
   from unsupported features, absence and semantic disagreement.
4. Test linked DWARF 4 and 5 output at multiple optimization levels,
   then split objects, packages, relocatable objects and versioned
   extensions. Use mutations of offsets, references and expected values.
5. Extend the profiles above feature by feature. Each addition needs a
   public contract, a runnable client and a precise version and errata
   review before advancing the reported coverage.
