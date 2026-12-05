# SQLELF row shapes

This API records the public row contract observed in SQLELF at commit
[`b6546b0dbcbc6ff4d8f07f820ee563a0dcab6fcd`](https://github.com/fzakaria/sqlelf/tree/b6546b0dbcbc6ff4d8f07f820ee563a0dcab6fcd).
The source inventory is `sqlelf/elf.py` at that revision.

`Silmaril.Elf.Sqlelf.Schema` names all twelve registered tables. `sqlSchema` preserves declaration
order, SQL storage class and nullable columns. `Relations E` contains independent projections for
all non-instruction tables. `InstructionRelation E I` keeps only the mnemonic domain abstract. The
upstream specialization is `I = String`, with operands remaining text.

Rows are lists. Duplicate rows remain observable through list membership, and no row ordering or key
constraint is promised. This leaves a later relation refinement free to choose bag inclusion or set
inclusion while preserving row presence through `RowPresent`.

SQLELF's cache flags make dynamic entries, headers, instructions, sections, strings, symbols,
relocations and DWARF tables optional at registration. Version requirement and definition generators
are registered by default. Instruction rows depend on Capstone's supported architecture and mode.
DWARF rows depend on pyelftools finding DWARF information. The row API records both optional and
backend-dependent availability without claiming that an unavailable view is an empty table.

The API is deliberately independent of the concrete ELF parser. A later adapter can map the verified
`Silmaril.Elf.File`, LIEF, or a sub-ELF representation into these rows and can state preservation for
any function `E → E'` without changing the row declarations.
