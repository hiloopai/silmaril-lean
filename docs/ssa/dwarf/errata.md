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

Issue numbers refer to entries on the committee's page. Each row names
the affected feature and the topic responsible for checking it.
An assignment is **open** unless the topic guide identifies a
corresponding result. Editorial changes can require no code.
Later additions to the live page require a new inventory.

| Sections | Issue numbers | Feature to check |
| --- | --- | --- |
| 1 | 200505.1 | Introduction, editorial |
| 2.5.1.5, 2.6.1.1.4, 7.5.5 | 230120.1 | Location and Info, module boundary for calls and implicit pointers |
| 2.5.1.7, D.1.3 | 230808.1 | Location, state at entry and example interpretation |
| 2.6.1.2 | 181205.1 | Location, unavailable pieces |
| 2.17 | 211022.1 | Location, empty ranges |
| 3.1.1, 6.2.4 | 210628.1 | Info and Line, relative path bases |
| 3.1.2–3, 7.5.5 | 200709.1, 250311.1, 221203.1 | Info and Location, ownership of split table bases and offsets |
| 3.2.5 | 181019.1 | Info, target entry of a unit import |
| 3.4 | 211103.1 | Bindings, tail calls and recursion |
| 3.9 | 200505.7, 241231.2 | Bindings and Location, range-limited scope |
| 5.7.10 | 180517.1 | Types, variant without discriminant |
| 6.1.1, 6.1.1.4.1 | 200505.2, 200505.4 | [Names](names.md), per-module indexes and augmented header bytes |
| 6.1.1.4.5, 6.1.1.4.7 | 210218.1, 250131.1 | Names, folding and parent offsets relative to entry pool |
| 6.2, 6.2.2, 6.2.4 | 240320.2, 200505.6, 180914.1 | Line, matrix compression, register wording and directory count |
| 6.3.1, 6.3.3.1, 7.3.2.2 | 200602.1 | [Macros](macros.md) and Line, split file table |
| 6.4.2.4 | 230103.1 | Frame, save and restore CFA rule with register rules |
| 7.3.1–3, B.2, F.1 | 211102.1 | Macros and Info, relocation and indirect split strings |
| 7.3.2.2, B.2 | 181003.1, 220708.1 | Info and Location, split references and CU restriction |
| 7.4 | 210622.1, 180326.1 | [Wire](wire.md) format widths and [Tables](tables.md) consistency for a supplied set of references |
| 7.5.3–4 | 180613.1, 221114.1, 171103.1 | Info, user ranges, indirect and implicit forms, call-origin class |
| 7.34 | 230329.1 | [Tables](tables.md) contiguity of independently delimited tables |
| A | 211108.1 | Info, applicability of artificial attribute |
| D.2.1, E.3.2 | 241231.1, 171130.1 | Editorial corrections to examples |
