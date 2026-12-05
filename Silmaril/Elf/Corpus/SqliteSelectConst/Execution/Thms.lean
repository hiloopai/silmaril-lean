module

public import Silmaril.Elf.Corpus.SqliteSelectConst.Execution.Defs
import Silmaril.Proofs.Elf.Corpus.SqliteSelectConst.Execution

public section

namespace Silmaril.Elf.Corpus.SqliteSelectConst

open Silmaril.Process Silmaril.Process.Mt
open Silmaril.Process.Mt.X86 (XCfg)
open Silmaril.X86 (Word)

theorem replay_lengths :
    ([Call.stepRow, .columnInt0, .stepDone].map fun call =>
      (call.pcs false pthreadLock pthreadUnlock).length) = [256, 63, 294] ∧
    ([Call.stepRow, .columnInt0, .stepDone].map fun call =>
      (call.pcs true pthreadLock pthreadUnlock).length) = [262, 69, 300] :=
  by decide +kernel

/-- Every ordinary fetch window is covered by the pinned ELF spans. -/
theorem replay_code_covered {fullMutex : Bool} {call : Call} {pc : Word}
    (member : pc ∈ call.pcs fullMutex pthreadLock pthreadUnlock) :
    pc = pthreadLock ∨ pc = pthreadUnlock ∨ ∀ i < 15, ∃ span ∈ Image.text,
      span.address ≤ pc.toNat + i ∧ pc.toNat + i < span.address + span.width :=
  Proofs.Elf.Corpus.SqliteSelectConst.replay_code_covered member

/-- Successful replay is a reachability witness for the SC process model. -/
theorem call_sound {fullMutex : Bool} {call : Call} {before after : XCfg Unit}
    (h : runCall fullMutex call before = some after) :
    MtReach (X86.mtX (environment fullMutex)) sc Prim.table (Base.none Unit)
      (enter call before) after :=
  Proofs.Elf.Corpus.SqliteSelectConst.call_sound h

theorem query_sound {fullMutex : Bool} {k : Int32} {row column done : XCfg Unit}
    (execution : runQuery fullMutex k = some (row, column, done)) :
    MtReach (X86.mtX (environment fullMutex)) sc Prim.table (Base.none Unit)
        (enter .stepRow (initial fullMutex k)) row ∧
      MtReach (X86.mtX (environment fullMutex)) sc Prim.table (Base.none Unit)
        (enter .columnInt0 row) column ∧
      MtReach (X86.mtX (environment fullMutex)) sc Prim.table (Base.none Unit)
        (enter .stepDone column) done :=
  Proofs.Elf.Corpus.SqliteSelectConst.query_sound execution

theorem frame_of_bytes {call : Call} {before after : Memory} (mapped : after.regions = before.regions)
    (bytes : call.frameBytes after = call.frameBytes before) :
    before.WritesWithin after (fun address => call.outside address = false) :=
  Proofs.Elf.Corpus.SqliteSelectConst.frame_of_bytes mapped bytes

end Silmaril.Elf.Corpus.SqliteSelectConst
