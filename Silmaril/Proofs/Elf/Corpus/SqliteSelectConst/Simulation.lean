module

public import Silmaril.Elf.Corpus.SqliteSelectConst.Execution.Thms
public import Silmaril.Proofs.Elf.Corpus.SqliteSelectConst.Maurer

public section

namespace Silmaril.Proofs.Elf.Corpus.SqliteSelectConst

open Silmaril.Elf.Corpus.SqliteSelectConst

theorem virtual_completes {fullMutex : Bool} {k : Int32}
    (checked : observeVirtual (initial fullMutex k).ms = some (expectedSqlite k)) :
    VirtualCompletes fullMutex k := by
  unfold observeVirtual runVirtual at checked
  cases hrow : runActions fixtureLayout (Call.stepRow.actions fixtureLayout)
      (fun _ => 0) (initial fullMutex k).ms with
  | none => rw [hrow] at checked; cases checked
  | some row =>
    rw [hrow] at checked
    simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def] at checked
    cases hcol : runActions fixtureLayout (Call.columnInt0.actions fixtureLayout) row.1 row.2 with
    | none => rw [hcol] at checked; cases checked
    | some column =>
      rw [hcol] at checked
      simp only [Option.bind_some] at checked
      cases hdone : runActions fixtureLayout (Call.stepDone.actions fixtureLayout) column.1 column.2 with
      | none => rw [hdone] at checked; cases checked
      | some done =>
        rw [hdone] at checked
        refine ⟨row, column, done, pga_run hrow, pga_run hcol, pga_run hdone, ?_⟩
        exact Option.some.inj checked

end Silmaril.Proofs.Elf.Corpus.SqliteSelectConst
