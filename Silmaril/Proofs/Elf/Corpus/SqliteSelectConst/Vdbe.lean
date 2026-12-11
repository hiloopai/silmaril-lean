module

public import Silmaril.Elf.Corpus.SqliteSelectConst.Defs
public import Silmaril.Formats.Sqlite.Vdbe.Thms

public section

namespace Silmaril.Proofs.Elf.Corpus.SqliteSelectConst

open Silmaril.Elf.Corpus.SqliteSelectConst
open Silmaril.Formats.Sqlite Vdbe

theorem production_and_scalar (database : Database) (k : Int32) :
    ∃ finish, run database (selectConstProgram5 k) 5 State.initial = .halted finish ∧
      run database (selectConstProgram4 k) 4 State.initial = .halted finish ∧
      finish.rows = [[.integer k.toInt64]] ∧ finish.halted = some 0 := by
  refine ⟨{ (State.initial.write 1 (.integer k.toInt64)) with
    pc := 3, rows := [[.integer k.toInt64]], halted := some 0 }, rfl, rfl, rfl, rfl⟩

theorem production_and_scalar_trace (database : Database) (k : Int32) :
    ∃ finish, Trace database (selectConstProgram5 k) State.initial finish ∧
      Trace database (selectConstProgram4 k) State.initial finish ∧
      finish.rows = [[.integer k.toInt64]] ∧ finish.halted = some 0 := by
  obtain ⟨finish, five, four, row, status⟩ := production_and_scalar database k
  have t5 := run_trace database (selectConstProgram5 k) 5 State.initial
  have t4 := run_trace database (selectConstProgram4 k) 4 State.initial
  rw [five] at t5
  rw [four] at t4
  exact ⟨finish, t5, t4, row, status⟩

end Silmaril.Proofs.Elf.Corpus.SqliteSelectConst
