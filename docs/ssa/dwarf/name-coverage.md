# Required names across DWARF 5 contributions

The [name-index reader](name-index.md) checks the byte layout and
the claims of present entries. An index can pass those checks and
still omit a useful definition. To check coverage, use
[Inventory.Defs](../../../Silmaril/Dwarf/Names/Inventory/Defs.lean)
and [Inventory.Thms](../../../Silmaril/Dwarf/Names/Inventory/Thms.lean)
in `Silmaril.Dwarf.Names.Inventory`.

## Choose the comparison

* Run `verify ctx obj tables keys` if a compiler or independent
  checker supplies the exact desired inventory. Each `Key` specifies
  the original spelling, resolved object, section, unit start,
  unit-relative DIE offset and tag.
* Run `verifyFacts ctx obj tables facts` for the per-DIE policy in
  [DWARF 5](https://dwarfstd.org/doc/DWARF5.pdf) §6.1.1.1. Include all
  selected units' effective facts, even for DIEs absent from the index.
  This entry point rejects unknown tags. Unavailable evidence must
  not be converted into an empty list or a false declaration flag.

Both calls check the links of every table, including nameless parents.
`Found` describes an exact spelling lookup with a linked DIE in at
least one table. `verify_sound` proves set equality with the supplied
keys. `verifyFacts_sound` gives `Found ↔ Required` for every key.
Ambiguity across units is preserved. Multiple physical copies of an
identical key count once. Select the complete list of contributions
and check each one's grammar separately with `Links.readChecked`.

## Per-DIE policy and assumptions

| Effective fact | Required spellings |
| --- | --- |
| Non-defining declaration | None |
| Namespace | Name, or `(anonymous namespace)` |
| Named type | Name |
| Named subprogram or inline with low PC, high PC, ranges or entry PC | Name and any linkage alias |
| Named label with one of those address attributes | Name |
| Named variable with a location containing DW_OP_addr or DW_OP_form_tls_address | Name |
| Other standard entry | None |

Type tags are enumerated by `PublicKind.types.allows` and the v5 additions
in `Fact.Eligible`. Supply address attribute numbers and **decoded
operator numbers**. An operand byte equal to 0x03 is not evidence
of DW_OP_addr. The caller supplies the complete effective attributes
after inheritance, the declaration status, and the relevant operators
across locations. The theorem is conditional on those facts. It
does not validate the extraction of facts, generation of code, or
the language-level equivalence of different definitions.

The policy can be stricter than a merged index using the permitted
deduplications of §6.1.1.3 or a vendor augmentation. For such a
producer, use explicit keys after applying an independent selection
policy. The DWARF 4 [public symbol checker](names.md) also accepts
an independent inventory through `validate`.

## Reproduce

```sh
lake build --wfail +Silmaril.Dwarf.Names.Inventory.Tests
lake env leanchecker --fresh Silmaril.Dwarf.Names.Inventory.Tests
lake env python3 docs/ssa/dwarf/name-index.py
```

The [tests](../../../Silmaril/Dwarf/Names/Inventory/Tests.lean) remove
a linkage alias, insert an extra key and change the object identity.
They also check declarations, TLS operators and absent addresses.
The [fixture client](../../../examples/dwarf/NameIndex.lean) derives
facts from all directly named DIEs of the separately traversed v5
units. It fails on inheritance or variable locations outside its
fixture profile. See the [producer requirements](name-index.md#reproduce).
The [probe](name-index.py) compiles and links the inputs without
executing the images.
