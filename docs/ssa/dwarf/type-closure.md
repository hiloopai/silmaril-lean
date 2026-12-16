# Extract the storage graph of requested types

Pass one or more type DIEs to `Silmaril.Dwarf.Types.Entries.Closure`.
The extractor discovers their dependencies and assigns dense IDs. Use the
[definitions](../../../Silmaril/Dwarf/Types/Entries/Closure/Defs.lean)
for execution and [Entries.Thms](../../../Silmaril/Dwarf/Types/Entries/Thms.lean)
for all [contracts](../../../Silmaril/Dwarf/Types/Entries/Closure/Thms.lean).
The [ordered layout API](type-layout.md) remains available for fixed IDs.

## What to supply

1. Supply an [Info](info.md) context with decoded units, linked sections
   and source byte order. For a variable or member with a direct type
   attribute, use `typeOf info.catalog source` to resolve its type DIE.
   A missing attribute, unbound source or failed resolution is an error.
   Choosing a variable in scope belongs to the caller.
2. To inspect structure alone, call `extract info roots origin` with a
   nonempty list of type targets and a bit origin. The optional final
   argument selects Info's profile. The default is standard.
3. For compiler correspondence, pair each target with an independently
   expected compiler ID. Call `verify info requests origin key ir`.
   The function `key table index` proposes a compiler ID **after**
   extraction. The compiler supplies `shapes` and `facts` independently.
   An existing extracted table can instead run `table.compare`.
4. On success, use `table.id? target` to recover its ID, `table.graph`
   for [storage queries](types.md#select-a-subobject), `table.labels` for
   qualified names and `table.storage.sized` for alignment and slot
   evidence. IDs belong to this extraction. Reordering requests can
   change IDs while preserving the set of targets.

The graph includes pointer targets, modifiers, element types, member
and base types and any explicit subrange index types. A record's
immediately nested class, structure, union and typedef DIEs do not
occupy member slots. They enter the graph if requested or referenced.
Remaining record children must describe supported members or bases.
Storage ordinals retain their order. No local variable lookup, scope
visibility, location evaluation or imported-declaration search is done.

## Incomplete types and nominal identity

A pointer has storage even when its referent is incomplete. A named,
childless record with an explicit true declaration flag and no claimed
layout becomes `Shape.declaration`. A chain of supported modifiers
around it keeps its identity and has unknown size. Such nodes occupy
the unsized suffix. They cannot supply by-value storage.
Missing size alone never establishes a declaration. A missing pointer
type denotes void under the original profile. A present broken link fails.

For each type the compiler must supply a `Fact`. Its label lists
enclosing namespace or record names and the local name, outermost
first, with a DWARF tag at each component. Names use Info's string
resolver and UTF-8 decoding. An absent local name gives an empty label.
A named type requires readable nonempty names throughout its supported
qualification chain. For example, `Node::Link` is
`[(0x13, "Node"), (0x16, "Link")]`.

A missing compiler fact is an error. A present fact with
`requirements := none` asserts absence of storage. A sized fact
contains exact type alignment and ordered slot requirements. The
[alignment rules](type-layout.md#alignment-evidence-and-obligations)
apply to both inferred and declared alignment. Inference is a heuristic.
No alignment value is fabricated for an incomplete type.

Compiler IDs must be injective across selected DIEs. All renamed edges
must match, even when two referents have identical storage. Labels
alone do not establish identity. The compiler projection must distinguish
separate DIEs, even if a compiler internally canonicalizes them.
Anonymous types depend on the proposed mapping, graph and independent
root IDs. The checker does not prove cross-unit type equivalence.

## What Lean proves

* `discover_iff` gives exactly the unbounded `Reach` relation for roots
  in the catalog. Each edge comes from an actual type attribute whose
  target satisfies `Info.Resolved`. Discovery expands at most the
  number of catalog entries. Pointer cycles need no depth cutoff.
* `schedule_order` preserves all entries and excludes later and self
  dependencies. `plan_complete` proves that an exact plan exists
  whenever a natural-number rank decreases along storage dependencies.
  The rank is a proof premise and is never an input. Pointer targets
  need no decrease. This completeness result covers discovery and
  scheduling. Other layout, name, alignment and ABI checks can still fail.
* `extract_sound` gives structurally checked units, exact reachability,
  distinct DIE coordinates and valid storage. The final checks include
  the sized/unsized partition. `Table.Describes.resolves` rules out
  every broken present storage link. `Table.Complies.same_targets`
  covers permutations and repeated roots.
* `verify_sound`, `Table.Complies.root` and `Table.Describes.pointer`
  give original graph correctness at **every** requested compiler root,
  exact nominal referents and compiler facts. All finite traversals and
  nested storage projections agree via `Graph.Correct.follow_eq` and
  `Graph.Correct.project_eq`. `Table.Describes.entry` exposes the
  original placement and alignment predicates, or explicit absence of storage.
* `Table.Complies.bytes` uses `Info.Payload.decode_payloads` when
  one decoded space supplied the catalog. Each selected entry then
  belongs to a unit with original DIE payloads and a terminated
  abbreviation table. Object associations and linked sections are inputs.

## Diagnostics and limits

`Issue` distinguishes invalid units or roots, a storage cycle,
bad links or names, unsupported entries, incomplete by-value storage
and inconsistent layout. Entry-specific diagnostics give unit ID,
absolute section offset and tag. Comparison distinguishes wrong roots,
collapsed identity, missing compiler facts, wrong shapes and wrong
nominal or alignment facts. The first failing check determines the error.
`discover` and `plan` alone collect only successfully resolved edges.
Use `extract` or `verify` before consuming a layout.

[DWARF 4](https://dwarfstd.org/doc/DWARF4.pdf) chapter 5 figure 15,
§§5.3, 5.5.1, 5.5.3 and 5.5.6 and
[DWARF 5](https://dwarfstd.org/doc/DWARF5.pdf) §§2.24, 5.3–5.4, 5.7.1,
5.7.3 and 5.7.6 describe the relevant qualifiers, aliases, declarations
and aggregate storage. The [static profile](type-layout.md#supported-storage)
gives edition-specific scalar, array, bit-field and access rules.
The [pinned errata](errata.md) correction to v5 §5.7.10 concerns
variants, which remain unsupported.

The checker excludes specification and signature proxies, incomplete
by-value objects, named types in local or anonymous enclosing scopes,
virtual bases, methods, dynamic bounds and DWARF 4 alignment extensions.
It does not validate unreferenced nested definitions beyond Info's unit
checks. Direct references use Info's resolution domains. Signature
recomputation is a [separate check](type-signatures.md).
Catalog scans and full target comparisons favor modest input sizes.
There is no completeness claim for unrestricted DWARF, language rules,
compiler provenance or unobserved runtime state.

## Reproduce

```sh
lake build --wfail +Silmaril.Dwarf.Types.Entries.Closure.Tests
lake env leanchecker --fresh Silmaril.Dwarf.Types.Entries.Closure.Tests
bash docs/ssa/dwarf/type-closure.sh
```

The [kernel tests](../../../Silmaril/Dwarf/Types/Entries/Closure/Tests.lean)
use original section bytes with cyclic, broken, repeated and disjoint
roots. The [driver](type-closure.sh) builds a linked C++14 fixture with
G++ and Clang in strict DWARF 4 and 5 on little-endian x86-64 Linux.
A separate [probe](type-closure.cpp) without debug information measures
sizes, alignments and offsets and asserts the pointer referents.
The [client](../../../examples/dwarf/TypeClosure.lean) supplies compiler
labels, identities, roles and qualifier edges from the source. It checks
the cycle through a typedef, pointer and const qualifier, a volatile
incomplete referent and two same-layout nested types. It rejects
redirection, renaming, missing facts, collapsed identities and false
alignment requirements. These compiler observations are executable
tests outside the kernel.
