module

public import Silmaril.Elf.Corpus.SqliteSelectConst.Resume.Defs
public import Silmaril.Formats.Sqlite.Vdbe.Boundary.Thms
import Silmaril.Proofs.Elf.Corpus.SqliteSelectConst.Resume.Protocol
import Silmaril.Proofs.Elf.Corpus.SqliteSelectConst.Resume.Column
import Silmaril.Proofs.Elf.Corpus.SqliteSelectConst.Resume.Return

/-! Compositional NOMUTEX contracts for the pinned SQLite shared object. -/

public section

namespace Silmaril.Elf.Corpus.SqliteSelectConst.Resume

open Silmaril.Process Silmaril.Process.Mt
open Silmaril.Process.Mt.X86 (XCfg)
open Silmaril.X86 (Word)
open Silmaril.Formats.Sqlite.Vdbe Silmaril.Formats.Sqlite.Vdbe.Boundary

/-- Both additional paths use the existing ELF instruction windows. -/
theorem code_covered {pc : Word} (h : pc ∈ firstPCs ∨ pc ∈ nextPCs) :
    ∀ i < 15, ∃ span ∈ Image.text,
      span.address ≤ pc.toNat + i ∧ pc.toNat + i < span.address + span.width :=
  Proofs.Elf.Corpus.SqliteSelectConst.Resume.code_covered h

theorem native_sound {c d : XCfg Unit} {e : Event} (ok : Edge native c e d) :
    MtReach (X86.mtX (environment false)) sc Prim.table (Base.none Unit) (enter .stepRow c) d :=
  Proofs.Elf.Corpus.SqliteSelectConst.Resume.native_sound ok

/-- The old Mem value and the immediate that produces the next row are independent. -/
theorem next_row {b k : Int32} {c : XCfg Unit} (h : Saved b true k 3 c) :
    ∃ r, Edge native c (intRow b) r ∧ observeCall r = yielded false b ∧ Saved b false b 6 r :=
  Proofs.Elf.Corpus.SqliteSelectConst.Resume.next_row h

/-- Shared Halt suffix. The input counter, Mem value and earlier immediate may vary. -/
theorem finish {b k : Int32} {steps : Word} {c : XCfg Unit} (h : Saved b false k steps c) :
    ∃ d, Edge native c (.halt 0) d ∧ observeCall d = Observation.expected k 101 3 0 :=
  Proofs.Elf.Corpus.SqliteSelectConst.Resume.finish h

theorem column_preserves {b k : Int32} {steps : Word} {c : XCfg Unit} (h : Saved b false k steps c) :
    ∃ d, runCall false .columnInt0 c = some d ∧
      observeCall d = (expectedQuery k).2.1 ∧ Saved b false k steps d :=
  Proofs.Elf.Corpus.SqliteSelectConst.Resume.column_call h

/-- Close every obligation of the generic simulation, including entry. -/
theorem simulation (db : Database) (a : Option Int32) (b : Int32) :
    Simulation db (program a b) native (plan a b) (machineInv a b) (vdbeInv a b) :=
  Proofs.Elf.Corpus.SqliteSelectConst.Resume.simulation db a b

/-- Both machines progress to the same first event and remain related. -/
theorem resume (db : Database) {a : Option Int32} {b : Int32} {c : XCfg Unit} {s : State}
    (h : Related (machineInv a b) (vdbeInv a b) c s) (active : s.halted = none) :
    ∃ e d t, Edge native c e d ∧ Next db (program a b) s e t ∧
      Related (machineInv a b) (vdbeInv a b) d t :=
  Boundary.resume (simulation db a b) h active

/-- With no simulation or reachability assumptions, one or two yields followed by DONE. -/
theorem complete (db : Database) (a : Option Int32) (b : Int32) :
    let events := (a.toList ++ [b]).map intRow ++ [.halt 0]
    ∃ d t, Walk (Edge native) (entry a b) events d ∧
      Walk (Next db (program a b)) State.initial events t ∧
      machineInv a b .done d ∧ vdbeInv a b .done t :=
  Proofs.Elf.Corpus.SqliteSelectConst.Resume.complete db a b

/-- Even identical full return observations can hide different future bytecode. -/
theorem observation_insufficient (a : Int32) :
    ∃ r s, Edge native (twoInitial a 0) (intRow a) r ∧
      Edge native (twoInitial a 1) (intRow a) s ∧ observeCall r = observeCall s ∧
      (native r).map Prod.fst ≠ (native s).map Prod.fst :=
  Proofs.Elf.Corpus.SqliteSelectConst.Resume.observation_insufficient a

/-- The original three-call protocol, by composition of local contracts. -/
theorem observe_query (k : Int32) : observeQuery false k = some (expectedQuery k) :=
  Proofs.Elf.Corpus.SqliteSelectConst.Resume.observe_query k

end Silmaril.Elf.Corpus.SqliteSelectConst.Resume
