module

meta import Silmaril.Elf.Corpus.SqliteSelectConst.Execution.Defs

/-! Executable regressions for the two connection modes and the signed operand.
The proof headers state the corresponding SC and VDBE contracts. -/

open Silmaril.Elf.Corpus.SqliteSelectConst

#guard observeQuery false 1 = some (expectedQuery 1)
#guard observeQuery true 1 = some (expectedQuery 1)
#guard observeQuery false (-2147483648) = some (expectedQuery (-2147483648))
#guard observeQuery true 2147483647 = some (expectedQuery 2147483647)
