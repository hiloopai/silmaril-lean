# DWARF for compiler validation

[DWARF 5](https://dwarfstd.org/doc/DWARF5.pdf) and its
[errata](https://dwarfstd.org/errata-dwarf5.html) define the target.
[DWARF 4](https://dwarfstd.org/doc/DWARF4.pdf) matters for existing
GCC and Clang output. The library is independent of the object format.
The [aggregate header](../../../Silmaril/Dwarf.lean) exports the reviewed topics.
The [Wasm consumer](../../../Silmaril/Wasm/Tools/Dwarf) has a separate
compatibility profile and a [checked reader adapter](wire.md#wasm).

## Coverage and work order

The [feature review](features.md) cross-references v4 and v5 sections,
released profiles, [pinned evidence](features.md#pinned-release-evidence)
and outstanding obligations. A link below
points to an independently released topic. Its public headers can be
imported directly, even before the aggregate includes them.
Each topic guide separates the executable profile, the proved contract,
test evidence and omissions. An entry in the work column is a goal.
The [pinned errata inventory](errata.md) distinguishes the corrections
modeled in these profiles from partial coverage, open work and editorial changes.
No claim of full chapter or version conformance follows from recognizing a section or reading a field.

| DWARF 5 division | Public results | Work by feature |
| --- | --- | --- |
| 1 Introduction | — | Track terminology, version differences and informative material separately from requirements. |
| 2 General description | [Location](location.md) · [Info](info.md) | Info for DIE trees, attributes and references. Location for expression stacks, composite and implicit values, lists, PC ranges and address tables. Bindings for scope, availability and declaration coordinates. |
| 3 Program scope entries | [Bindings](bindings.md) | Unit kinds, modules, namespaces, imports, subprograms, lexical and inlined scopes, calls, exceptions and entry points. |
| 4 Data object and object list entries | [Bindings](bindings.md) | Variables, constants, parameters, common blocks, namelists and object lifetime. |
| 5 Type entries | [Types](types.md) · [Type signatures](type-signatures.md) | Base, derived and aggregate types, dimensions, members, variants, generics, signatures and ABI layout. |
| 6.1 Lookup | [Names](names.md) · [Coverage](name-coverage.md) | Name tables and address ranges, hash and index validation against independently selected units and DIEs. |
| 6.2 Line numbers | [Line](line.md) | Versioned prologues, file tables, opcode machine, sequences and lookup. |
| 6.3 Macros | [Macros](macros.md) | Definitions, removal, inclusion stack, imported units and string references. |
| 6.4 Call frames | [Frame](frame.md) · [ELF profile](frame-elf.md) | CIE/FDE linkage, rule machine, CFA computation and caller recovery. |
| 7 Data representation | [Wire](wire.md) · [Tables](tables.md) · [Package](package.md) · [Info](info.md) · [Framing](framing.md) · [Packed framing](packed.md) | Unit and abbreviation headers, form classes, opcode tables, indexed offsets, supplementary files, split units and package indexes. |
| Appendices | — | Check attribute applicability, code tables and examples against the relevant topic. Track producer conventions and examples separately. |

For compiler output, start with [bounded reads and checked writes](wire.md)
and [table layout](tables.md), then follow references through units.
V4 type units, legacy lists and public tables have separate profiles.
Segmented addresses and v5 split and supplementary objects are standard
features. The [compatibility review](features.md#compatibility-choices)
separates these from producer extensions and object-format conventions.

## Two distinct obligations

Use the [joint snapshot checker](validation.md) to validate a concrete
local and its caller against the same register and memory observations.

Format validation checks field encodings, bounds, grammar, links and
version constraints. Semantic validation needs independent evidence.
At a given PC compare a decoded row with a compiler source map, a reported
value with the IR execution and machine state, or an unwind result with
a saved caller state. An absent binding, unsupported opcode, malformed
input and a successfully recovered zero must remain distinguishable.
Wire establishes only facts about bytes.

## Releasing an independent topic

Link each new guide from its numbered row or from an already linked
topic guide in the same change. Check from the repository root with
`node tests/ssa/krishnaswami/check_docs.cjs`. This walks the links
from the SSA index and checks local files and heading targets.

When updating the aggregate, export the topic's public theorem header.
Runtime consumers can import the topic's definitions separately.
The [axiom audit](../../../tests/dwarf/Axioms.lean) loads the built
aggregate and Wasm Wire adapter through Lean's private import level.
It inspects the declaration dependencies of the entire DWARF proof
closure, including private helper theorems. A new theorem header
exported through a topic participates automatically. Standalone tests
and other adapters have their own checks.
At integration time run the [catalog check](catalog.py)
to find headers missing from the public aggregate. It follows the repository's
one-module-per-line import convention. Pass `--errata FILE` to also
verify the uncompressed HTML digest and compare the listed issue IDs.
With a checkout containing the reviewed history, `--evidence` checks
that the pinned release files exist at ancestors of the baseline
and lists topic files changed since then. Neither option assesses
the meaning of a theorem or correction.

```sh
lake build --wfail +Silmaril.Dwarf +Silmaril.Wasm.Tools.Dwarf.Wire.Thms
lake env lean -DwarningAsError=true tests/dwarf/Axioms.lean
lake env leanchecker --fresh Silmaril.Dwarf
lake env leanchecker --fresh Silmaril.Wasm.Tools.Dwarf.Wire.Thms
node tests/ssa/krishnaswami/check_docs.cjs
python3 docs/ssa/dwarf/catalog.py
```
