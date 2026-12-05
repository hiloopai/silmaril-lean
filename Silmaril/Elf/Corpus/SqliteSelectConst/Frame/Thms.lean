module

public import Silmaril.Elf.Corpus.SqliteSelectConst.Frame.Defs
public import Silmaril.Elf.Corpus.SqliteSelectConst.Execution.Thms
import Silmaril.Proofs.Elf.Corpus.SqliteSelectConst.Frames

public section

namespace Silmaril.Elf.Corpus.SqliteSelectConst

open Silmaril.Process.Mt.X86 (XCfg)

/-- Every signed operand has a complete replay in both mutex modes. The
frame check records unchanged bytes outside the three store footprints. -/
theorem query_has_frame (fullMutex : Bool) (k : Int32) : frameCheck fullMutex k :=
  Proofs.Elf.Corpus.SqliteSelectConst.checked_frames fullMutex k

/-- Column extraction leaves the return-code field unchanged, in addition
to the bytes outside its scratch stack and the return-code field. -/
theorem query_frames {fullMutex : Bool} {k : Int32} {row column done : XCfg Unit}
    (execution : runQuery fullMutex k = some (row, column, done)) :
    (initial fullMutex k).ms.WritesWithin row.ms (fun a => Call.stepRow.outside a = false) ∧
      row.ms.WritesWithin column.ms (fun a => Call.columnInt0.outside a = false) ∧
      column.ms.WritesWithin done.ms (fun a => Call.stepDone.outside a = false) ∧
      valueAt row 0x201034 4 = valueAt column 0x201034 4 :=
  Proofs.Elf.Corpus.SqliteSelectConst.query_frames execution

/-- The little-endian bytes of the administrative fields written by each call. -/
theorem query_fixed_stores {fullMutex : Bool} {k : Int32} {row column done : XCfg Unit}
    (execution : runQuery fullMutex k = some (row, column, done)) :
    (∀ span ∈ Call.stepRow.fixedStores, row.ms.readBytes span.address span.width = some span.bytes) ∧
    (∀ span ∈ Call.columnInt0.fixedStores, column.ms.readBytes span.address span.width = some span.bytes) ∧
    (∀ span ∈ Call.stepDone.fixedStores, done.ms.readBytes span.address span.width = some span.bytes) :=
  Proofs.Elf.Corpus.SqliteSelectConst.query_fixed_stores execution

end Silmaril.Elf.Corpus.SqliteSelectConst
