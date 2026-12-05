module

public import Silmaril.Elf.Corpus.SqliteSelectConst.Defs
public import Silmaril.Formats.Sqlite.Vdbe.Thms
public import Silmaril.Elf.Corpus.SqliteSelectConst.Execution.Thms
public import Silmaril.Elf.Corpus.SqliteSelectConst.Frame.Thms
public import Silmaril.Elf.Corpus.SqliteSelectConst.Image.Thms
import Silmaril.Proofs.Elf.Corpus.SqliteSelectConst.BinaryValues
import Silmaril.Proofs.Elf.Corpus.SqliteSelectConst.Maurer
import Silmaril.Proofs.Elf.Corpus.SqliteSelectConst.Vdbe
import Silmaril.Proofs.Elf.Corpus.SqliteSelectConst.Execution
import Silmaril.Proofs.Elf.Corpus.SqliteSelectConst.Simulation
import Silmaril.Proofs.Elf.Corpus.SqliteSelectConst.Values

public section

namespace Silmaril.Elf.Corpus.SqliteSelectConst

open Silmaril.Formats.Sqlite Vdbe
open Silmaril.Process (Memory)
open Silmaril.Process.Mt.MaurerPGA (Registers Placement)

/-- The extra production jump changes neither the row nor the halted state. -/
theorem production_and_scalar (database : Database) (k : Int32) :
    ∃ finish, Trace database (selectConstProgram5 k) State.initial finish ∧
      Trace database (selectConstProgram4 k) State.initial finish ∧
      finish.rows = [[.integer k.toInt64]] ∧ finish.halted = some 0 :=
  Proofs.Elf.Corpus.SqliteSelectConst.production_and_scalar_trace database k

theorem actions_frame {p : Layout} {call : Call} {regs regs' : Registers}
    {memory memory' : Memory} (run : runActions p (call.actions p) regs memory = some (regs', memory')) :
    memory.WritesWithin memory' (fun a => ∃ l ∈ writeFootprint (call.actions p), p.address l = a) :=
  Proofs.Elf.Corpus.SqliteSelectConst.actions_frame run

theorem pga_run {p : Layout} {call : Call} {regs regs' : Registers} {t : Nat}
    {memory memory' : Memory} (run : runActions p (call.actions p) regs memory = some (regs', memory')) :
    Relation.ReflTransGen (virtualStep t) (atPga p (call.pga p) 0 regs, memory)
      (atPga p (call.pga p) (call.actions p).length regs', memory') :=
  Proofs.Elf.Corpus.SqliteSelectConst.pga_run run

/-- Lift matching replay observations to the process, PGA and VDBE semantics. -/
theorem select_const_of_replay {fullMutex : Bool} {k : Int32} (database : Database)
    (binary : observeQuery fullMutex k = some (expectedQuery k))
    (virtual : observeVirtual (initial fullMutex k).ms = some (expectedSqlite k)) :
    BinaryCompletes fullMutex k ∧ VirtualCompletes fullMutex k ∧
      ∃ finish, Trace database (selectConstProgram5 k) State.initial finish ∧
        Trace database (selectConstProgram4 k) State.initial finish ∧
        finish.rows = [[.integer k.toInt64]] ∧ finish.halted = some 0 :=
  ⟨Proofs.Elf.Corpus.SqliteSelectConst.binary_completes binary,
    Proofs.Elf.Corpus.SqliteSelectConst.virtual_completes virtual, production_and_scalar database k⟩

/-- The ABI and SQLite observations of all three calls for every signed operand. -/
theorem observe_query (fullMutex : Bool) (k : Int32) :
    observeQuery fullMutex k = some (expectedQuery k) :=
  Proofs.Elf.Corpus.SqliteSelectConst.observed_values fullMutex k

/-- At each API return, the x86 and PGA executions agree on the SQLite observation. -/
theorem query_refines_virtual (fullMutex : Bool) (k : Int32) :
    (observeQuery fullMutex k).map (fun (row, column, done) =>
      (row.sqlite, column.sqlite, done.sqlite)) = observeVirtual (initial fullMutex k).ms := by
  rw [observe_query, Proofs.Elf.Corpus.SqliteSelectConst.virtual_values]
  rfl

/-- The binary replay and PGA protocol realize the common VDBE row and halt
observation for each signed 32-bit constant. -/
theorem select_const (fullMutex : Bool) (database : Database) (k : Int32) :
    BinaryCompletes fullMutex k ∧ VirtualCompletes fullMutex k ∧
      ∃ finish, Trace database (selectConstProgram5 k) State.initial finish ∧
        Trace database (selectConstProgram4 k) State.initial finish ∧
        finish.rows = [[.integer k.toInt64]] ∧ finish.halted = some 0 :=
  select_const_of_replay database (observe_query fullMutex k)
    (Proofs.Elf.Corpus.SqliteSelectConst.virtual_values fullMutex k)

/-- The production `SELECT 1` calls return ROW, one, and DONE in either mode. -/
theorem select_one (fullMutex : Bool) (database : Database) :
    BinaryCompletes fullMutex 1 ∧ VirtualCompletes fullMutex 1 ∧
      ∃ finish, Trace database (selectConstProgram5 1) State.initial finish ∧
        Trace database (selectConstProgram4 1) State.initial finish ∧
        finish.rows = [[.integer 1]] ∧ finish.halted = some 0 :=
  select_const fullMutex database 1

end Silmaril.Elf.Corpus.SqliteSelectConst
