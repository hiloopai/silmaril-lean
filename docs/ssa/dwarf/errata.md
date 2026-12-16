# DWARF 5 corrections

The DWARF Debugging Information Format Committee publishes
[version 5](https://dwarfstd.org/doc/DWARF5.pdf),
[version 4](https://dwarfstd.org/doc/DWARF4.pdf) and the
[version 5 errata](https://dwarfstd.org/errata-dwarf5.html).
These are the artifacts used for the [coverage inventory](README.md).

| Archived artifact | SHA-256 |
| --- | --- |
| [Version 5 PDF](https://web.archive.org/web/20261203214123id_/https://dwarfstd.org/doc/DWARF5.pdf) | `cc9a9b49163aa7c65923b45ade0df6f5dff5ee50ecf8e5938c03ffbfa06a25e4` |
| [Version 4 PDF](https://web.archive.org/web/20261129082047id_/https://dwarfstd.org/doc/DWARF4.pdf) | `b0b88aab5cd07e3d9d45cc6780b74c0bac418c7d0b295e85f8a56b436b61c506` |
| [Errata as archived on 2026-01-07](https://web.archive.org/web/20260107005743id_/https://dwarfstd.org/errata-dwarf5.html), HTML | `698407c593359b423fb703e188fc2c984d4a423b08b67ca7360dda505932e25b` |
| Same errata, gzip representation | `1b9dc59fdb6696fd710aa67831c88ab942bc46a3366fee1a1c1723f5ab2f1cec` |

## Feature inventory

The [feature review](features.md) identifies the public baseline.
These 35 issue IDs come from the January snapshot. **Modeled** means
that the stated rule appears in the named profile. **Partial** gives
the limit of that coverage. **Open** means there is no result here
covering the correction. **Editorial** covers wording or examples.
An issue can affect several sections. The tests linked below exercise
profiles, without certifying each correction or any later edits.

| Sections | Issues | Disposition in the reviewed profiles |
| --- | --- | --- |
| 1 | 200505.1 | Editorial. |
| 2.5.1.5, 2.6.1.1.4, 7.5.5 | 230120.1 | Partial. [Info](info.md) confines section-relative DIE references to one object. Expression calls and implicit pointers still need the same boundary. |
| 2.5.1.7, D.1.3 | 230808.1 | Partial. [Location](location.md) uses entry registers for a single register description. General entry expressions are open. |
| 2.6.1.2 | 181205.1 | Modeled. A piece without a description is unavailable. See `hole_unavailable`. |
| 2.17 | 211022.1 | Modeled. Equal endpoints cover no PC. See the [list tests](../../../Silmaril/Dwarf/Location/SectionTests.lean). |
| 3.1.1, 6.2.4 | 210628.1 | Partial. [Line](line.md) retains path components. Resolving them against the linked image remains external. |
| 3.1.2–3, 7.5.5 | 200709.1, 250311.1, 221203.1 | Partial. [Package](package.md#physical-identity-and-inheritance) preserves the owner of inherited attributes, distinguishes address and local string/list bases and translates supported offsets. Indexed ranges still need interpretation in the selected partition. |
| 3.2.5 | 181019.1 | Open. A resolved link alone does not check the root kind of an imported unit. |
| 3.4 | 211103.1 | Partial. [Bindings](bindings.md) allows a missing return PC. This alone cannot identify recursion or an optimized-out call. |
| 3.9 | 200505.7, 241231.2 | Modeled for supported reduced scopes. See the [bindings examples](../../../Silmaril/Dwarf/Bindings/Examples.lean) for the first bounded interval and explicit ranges. |
| 5.7.10 | 180517.1 | Open. [Types](types.md) excludes variants without a discriminant. |
| 6.1.1, 6.1.1.4.1 | 200505.2, 200505.4 | Partial. [Names](names.md) uses an explicit object and augmentation bytes, with only the empty and opt-in LLVM0700 cases. |
| 6.1.1.4.5, 6.1.1.4.7 | 210218.1, 250131.1 | Modeled. The [bounded index](name-index.md) checks Unicode 9 simple folding, pool-relative parent offsets and nearest ancestry. The older projection retains its ASCII restriction. |
| 6.2, 6.2.2, 6.2.4 | 240320.2, 200505.6, 180914.1 | Modeled in the reader. Matrix events retain flags and discriminators. The v5 directory table has a count. See the [line tests](../../../Silmaril/Dwarf/Line/Checks.lean). Producer compression is open. |
| 6.3.1, 6.3.3.1, 7.3.2.2 | 200602.1 | Partial. [Macros](macros.md#string-and-file-domains) uses the root macro header to select a line-table boundary in a standalone DWO. Package and supplementary file tables need further integration. |
| 6.4.2.4 | 230103.1 | Modeled. [Frame](frame.md) saves and restores the CFA with the register rules. See the [state-stack test](../../../Silmaril/Dwarf/Frame/Tests.lean). |
| 7.3.1–3, B.2, F.1 | 211102.1 | Partial. Info and the split [macro profile](macros.md) reject direct split string offsets. Package translates partition offsets. General relocation and cross-section semantics remain open. |
| 7.3.2.2, B.2 | 181003.1, 220708.1 | Partial. Info rejects split ref_addr. [Package](package.md) requires one split unit per info cell. This does not impose the standalone file limit on every supplied catalog. Expression references remain open. |
| 7.4 | 210622.1, 180326.1 | Partial. [Wire](wire.md) uses the format's offset width. [Tables](tables.md) checks format agreement on selected contributions. No global discovery of all references of a unit. |
| 7.5.3–4 | 180613.1 | Partial. [Framing](framing.md#opaque-names-and-scope) can skip vendor attributes with known forms. It assigns no attribute class. General vendor tags and forms are unsupported. |
| 7.5.3–4 | 221114.1, 171103.1 | Modeled. Payload proves exact indirect selectors and both placements of implicit constants. The reference class of call origins has [Info tests](../../../Silmaril/Dwarf/Info/Tests.lean). |
| 7.34 | 230329.1 | Partial. [Traversal](info.md) checks the complete abbreviation and unit sections. [Tables](tables.md) checks framing, [Package](package.md) dense cells and [Macros](macros.md) the full terminated section. Since the baseline, [Aranges](aranges.md) checks consecutive sets including their internal padding. A prefix lookup cannot certify the unread suffix. Other sections need their own grammar. |
| A | 211108.1 | Informative. A general applicability check for the artificial attribute is open. |
| D.2.1, E.3.2 | 241231.1, 171130.1 | Editorial corrections to examples. |
