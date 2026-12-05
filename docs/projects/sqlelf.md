# SQLELF row shapes

This API records the public row contract observed in SQLELF at commit
[`b6546b0dbcbc6ff4d8f07f820ee563a0dcab6fcd`](https://github.com/fzakaria/sqlelf/tree/b6546b0dbcbc6ff4d8f07f820ee563a0dcab6fcd).
The source inventory is `sqlelf/elf.py` at that revision.

`Silmaril.Elf.Sqlelf.Schema` names all twelve registered tables. `sqlSchema` preserves declaration
order and emitted storage classes. Its nullable bit records whether the generator can emit SQL
NULL, and does not claim a SQLite DDL affinity or constraint. `Relations E` contains independent
projections for all non-instruction tables. `InstructionRelation E I` keeps only the mnemonic
domain abstract. The upstream specialization is `I = String`, with operands remaining text.

Rows are lists. Duplicate rows remain observable through list membership, and no row ordering or key
constraint is promised. This leaves a later relation refinement free to choose bag inclusion or set
inclusion while preserving row presence through `RowPresent`.

SQLELF registers all twelve generators unconditionally. `cacheFlag` records the `CacheFlag` that
controls whether each generator is materialized as its ordinary table. Without that flag the same
row type is available through the virtual `raw_` alias. `backend` records whether a view depends on
LIEF, Capstone, or pyelftools. Instruction rows depend on Capstone's supported architecture and
mode. DWARF generators yield no rows when the input has no DWARF information, which is distinct
from a view that was not registered.

The API is deliberately independent of the concrete ELF parser. A later adapter can map the verified
`Silmaril.Elf.File`, LIEF, or a sub-ELF representation into these rows and can state preservation for
any function `E → E'` without changing the row declarations.
