# DWARF 5 feature map

Use this map with the [topic guides](README.md) and
[errata inventory](errata.md). Numbers refer to DWARF 5. A topic name
assigns work. Only the linked guides' explicit profiles and theorem
statements describe released support.

## Information and meaning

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
| 7.30, 7.34 | Cross-section dependencies and contiguous table layout. | Info, Tables |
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
