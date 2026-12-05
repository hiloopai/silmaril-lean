module

public import Silmaril.Elf.Corpus.SqliteSelectConst.Execution.Defs
import Silmaril.Proofs.Elf.Corpus.SqliteSelectConst.Evaluation

public section

namespace Silmaril.Proofs.Elf.Corpus.SqliteSelectConst

open Silmaril.Elf.Corpus.SqliteSelectConst
open Silmaril.Process Silmaril.Process.Mt

-- Evaluate the actual scheduler and its captured PC checks. The local rules
-- evaluate byte lookups without reducing the host-sized hash table.
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000
set_option cbv.maxSteps 20000000

attribute [local cbv_opaque] Memory.install Std.ExtHashMap.emptyWithCapacity install
attribute [local cbv_opaque] Nat.div Nat.mod Nat.shiftRight
attribute [local cbv_eval] get_install get_spans get_empty

private theorem observed_one_null : observeQuery false 1 = some (expectedQuery 1) := by cbv

private theorem observed_one_full : observeQuery true 1 = some (expectedQuery 1) := by cbv

theorem observed_one (fullMutex : Bool) :
    observeQuery fullMutex 1 = some (expectedQuery 1) := by
  cases fullMutex
  · exact observed_one_null
  · exact observed_one_full

theorem virtual_one (fullMutex : Bool) :
    observeVirtual (initial fullMutex 1).ms = some (expectedSqlite 1) := by
  cases fullMutex <;> cbv

end Silmaril.Proofs.Elf.Corpus.SqliteSelectConst
