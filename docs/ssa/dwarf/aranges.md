# Address lookup in DWARF 4 and 5

Use [Aranges.Defs](../../../Silmaril/Dwarf/Names/Aranges/Defs.lean)
for execution and [Aranges.Thms](../../../Silmaril/Dwarf/Names/Aranges/Thms.lean)
for proofs. The namespace is `Silmaril.Dwarf.Names.Aranges`.
This opt-in API reads version 2 `.debug_aranges`. It finds candidate
compilation units by address. The older [flat reader](names.md)
and [DIE range lists](location.md) have separate contracts.

## Select a check

| Entry point | Input and result |
| --- | --- |
| `(read endian).run cursor` | One bounded set and a cursor at the next byte. No unit or address truth is assumed. |
| `check profile catalog object table inventory` | Check a selected unit and descriptor set. This operation alone makes no claim about the original bytes. |
| `readChecked endian cursor profile catalog object inventory` | Check both the encoding and the inventory. Errors distinguish byte decoding from owner or inventory failure. |
| `checkSection endian profile catalog object cursor inventories` | Check one set per inventory in order and exhaust the supplied slice. Use `Wire.Cursor.ofBytes` for a whole section. Missing sets and leftover bytes fail. |
| `candidates object tables selector pc` | All matching unit IDs, one per matching set. Use `table.lookup selector pc` for individual intervals. |

Use `none` for flat addressing and `some n` for segment number
`n`, even if `n` is zero. Overlapping hits are retained. Every
interval includes its first address and excludes its upper endpoint.
An empty lookup in a checked table is a successful negative result
about the selected inventory.

## Representation

[DWARF 4](https://dwarfstd.org/doc/DWARF4.pdf) §§6.1.2 and 7.20 and
[DWARF 5](https://dwarfstd.org/doc/DWARF5.pdf) §§6.1.2 and 7.21
specify the layout. `Encodes` uses [Wire](wire.md) field and partition
relations for the initial length, version, unit offset, widths and
padding. `Run` derives a sequence of descriptor triples ending in
one all-zero triple. It refers to neither parser steps nor fuel.
`read_iff` proves both directions and `Encodes.unique` identifies
the table and final cursor.

* Both byte orders and both initial length formats are supported.
  Address and selector widths are separate octets. Address width
  must be positive. A zero selector width consumes no bytes.
* The first tuple is aligned relative to the start of this set,
  counting the initial length. Its stride is the selector width
  plus twice the address width. Padding octets are unconstrained.
* A nonterminal descriptor must have positive length. This profile
  also requires the exclusive end to fit within or exactly at the
  upper boundary of the address space.

`Encodes.aligned` proves alignment and less than one tuple of padding.
`Encodes.items` gives validity and representability.
`Encodes.extent` gives the exact byte count, progress and preservation
of the original bytes and limit. `checkSection_iff` characterizes the
whole checked sequence. `Complete.extent` accounts for the entire
slice. Internal header padding belongs to the set. There is no padding
between sets. See [v5 erratum 230329.1](https://dwarfstd.org/issues/230329.1.html).

## Ownership and truth

Supply relocated sections and an [Info](info.md) catalog for the same
object. An inventory names an object, section and header offset, a
selector width and a list of descriptors. The link check requires one
structurally well-formed ordinary or skeleton CU at that identity in
`.debug_info`, with the advertised address width. It inherits Info's
1/2/4/8-byte address profile. DWARF 4 §6.1.2 also mentions
`.debug_types`. This checker follows the `.debug_info` header field
in §7.20 and does not resolve type-unit owners.

`Correct.lookup_iff` and `Complete.candidates_iff` give exact
membership relative to independently supplied inventories. Reordering
or repeating a descriptor within a set does not affect this comparison.
Splitting one interval into two changes the inventory even when its
union is unchanged. The list of sets itself is ordered.

The grammar does not prove that a range contains an instruction,
that a DIE describes it, or that all program addresses are indexed.
The caller must establish catalog provenance, target selector meaning,
relocation, intended ranges and the set of required units. This reader
does not implement segment-to-linear address translation or a writer.

## Reproduce

```sh
lake build --wfail +Silmaril.Dwarf.Names.Aranges.Tests +Silmaril.Dwarf.Info.Traversal.Defs
lake env leanchecker --fresh Silmaril.Dwarf.Names.Aranges.Tests
lake env python3 docs/ssa/dwarf/aranges.py
```

The [tests](../../../Silmaril/Dwarf/Names/Aranges/Tests.lean) include
unaligned set starts, nonzero padding, segmented and flat addresses,
overlaps, the highest address, missing terminators, duplicate owners
and mismatched inventories. The [probe](aranges.py) and
[client](../../../examples/dwarf/Aranges.lean) require GCC, Clang
(`CLANG` override), GNU binutils and little-endian x86-64 ELF.
Each linked image has a v4 CU and a v5 CU. The checker compares
CU offsets with `readelf` and two function extents per CU with
`nm -S`. It uses function sections in DWARF32 and DWARF64 at
`-O0` and `-O2`. The probe never runs the compiled images.
