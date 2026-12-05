module

public import Silmaril.Elf.Corpus.SqliteSelectConst.Execution.Defs

@[expose] public section

namespace Silmaril.Elf.Corpus.SqliteSelectConst

open Silmaril.Process (Memory)

/-- Fixed store values at each return, beyond the program counter, statement
state, row pointer, and Mem fields covered by `observeCall`. -/
def Call.fixedStores : Call → List Image.Span
  | .stepRow =>
    [⟨0x200050, 4, 100⟩, ⟨0x2000d8, 4, 1⟩, ⟨0x2000e4, 4, 0⟩, ⟨0x200198, 4, 0⟩,
     ⟨0x200298, 4, 0⟩, ⟨0x20102c, 4, 3⟩, ⟨0x201034, 4, 0⟩, ⟨0x201048, 8, 0⟩,
     ⟨0x2010e4, 4, 4⟩, ⟨0x2010ec, 4, 1⟩, ⟨0x202004, 4, 1⟩]
  | .columnInt0 => [⟨0x201034, 4, 0⟩]
  | .stepDone =>
    [⟨0x200050, 4, 101⟩, ⟨0x2000d8, 4, 0⟩, ⟨0x2000e4, 4, 0⟩, ⟨0x200298, 4, 0⟩,
     ⟨0x201034, 4, 0⟩, ⟨0x201048, 8, 0⟩, ⟨0x2010c4, 1, 0⟩, ⟨0x2010e4, 4, 5⟩]

def Call.checkFixedStores (call : Call) (memory : Memory) : Bool :=
  call.fixedStores.all fun span => memory.readBytes span.address span.width == some span.bytes

/-- The frame observations of the successful binary replay. Call 2 can
physically write the statement's return-code field. The value observations
record that it wrote back the entry value and check the administrative stores. -/
def frameCheck (mode : Bool) (k : Int32) : Prop :=
  match runQuery mode k with
  | none => False
  | some (row, column, done) =>
    let before := (initial mode k).ms
    Call.stepRow.frameBytes row.ms = Call.stepRow.frameBytes before ∧
      Call.columnInt0.frameBytes column.ms = Call.columnInt0.frameBytes row.ms ∧
      Call.stepDone.frameBytes done.ms = Call.stepDone.frameBytes column.ms ∧
      row.ms.regions = before.regions ∧ column.ms.regions = row.ms.regions ∧
      done.ms.regions = column.ms.regions ∧ valueAt row 0x201034 4 = valueAt column 0x201034 4 ∧
      Call.stepRow.checkFixedStores row.ms = true ∧
      Call.columnInt0.checkFixedStores column.ms = true ∧ Call.stepDone.checkFixedStores done.ms = true

end Silmaril.Elf.Corpus.SqliteSelectConst
