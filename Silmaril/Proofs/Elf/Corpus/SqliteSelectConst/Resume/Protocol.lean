module

public import Silmaril.Elf.Corpus.SqliteSelectConst.Resume.Defs
import Silmaril.Formats.Sqlite.Vdbe.Boundary.Thms
import Silmaril.Proofs.Elf.Corpus.SqliteSelectConst.Resume.Abstract
import Silmaril.Proofs.Elf.Corpus.SqliteSelectConst.Resume.Return
import Silmaril.Proofs.Elf.Corpus.SqliteSelectConst.Resume.Single
import Silmaril.Proofs.Elf.Corpus.SqliteSelectConst.Resume.First
import Silmaril.Proofs.Elf.Corpus.SqliteSelectConst.Resume.Next
import Silmaril.Proofs.Elf.Corpus.SqliteSelectConst.Resume.Last
import Silmaril.Proofs.Elf.Corpus.SqliteSelectConst.Resume.Column

public section

namespace Silmaril.Proofs.Elf.Corpus.SqliteSelectConst.Resume

open Silmaril.Elf.Corpus.SqliteSelectConst Silmaril.Elf.Corpus.SqliteSelectConst.Resume
open Silmaril.Process.Mt.X86 (XCfg)
open Silmaril.X86 (Word)
open Silmaril.Formats.Sqlite.Vdbe Silmaril.Formats.Sqlite.Vdbe.Boundary

private theorem row_edge {pcs : List Word} {c r : XCfg Unit} {more : Bool} {k : Int32}
    (ok : invoke pcs c = some r) (bounds : pcs.length ≤ 294 ∧ callerReturn ∉ pcs)
    (obs : observeCall r = yielded more k) : Edge native c (intRow k) r := by
  apply edge_of_call ok bounds
  · rw [obs]; rfl
  · simp [obs, yielded, Observation.expected, outcome, intRow]

theorem next_row {b k : Int32} {c : XCfg Unit} (h : Saved b true k 3 c) :
    ∃ r, Edge native c (intRow b) r ∧ observeCall r = yielded false b ∧ Saved b false b 6 r := by
  obtain ⟨r, run, obs, saved⟩ := next_call h
  exact ⟨r, row_edge run (by decide +kernel) obs, obs, saved⟩

theorem finish {b k : Int32} {steps : Word} {c : XCfg Unit} (h : Saved b false k steps c) :
    ∃ d, Edge native c (.halt 0) d ∧ observeCall d = Observation.expected k 101 3 0 := by
  obtain ⟨d, run, obs⟩ := last_call h
  refine ⟨d, edge_of_call run (by decide +kernel) ?_ ?_, obs⟩
  · rw [obs]; rfl
  · simp [obs, Observation.expected, outcome]

private theorem machine_steps (a : Option Int32) (b : Int32) :
    Implements (plan a b) (machineInv a b) (Edge native) := by
  intro l c e l' inv edge
  cases l with
  | ready =>
    change c = entry a b at inv
    subst c
    cases a with
    | none =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj edge)
      obtain ⟨r, run, obs, saved⟩ := single_call b
      exact ⟨r, row_edge run (by decide +kernel) obs, obs, 4, saved⟩
    | some k =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj edge)
      obtain ⟨r, run, obs, saved⟩ := first_call k b
      exact ⟨r, row_edge run (by decide +kernel) obs, k, rfl, obs, saved⟩
  | first =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj edge)
    obtain ⟨_, _, _, saved⟩ := inv
    obtain ⟨r, run, obs, last⟩ := next_row saved
    exact ⟨r, run, obs, 6, last⟩
  | last =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj edge)
    obtain ⟨_, _, saved⟩ := inv
    exact finish saved
  | done => cases edge

theorem simulation (db : Database) (a : Option Int32) (b : Int32) :
    Simulation db (program a b) native (plan a b) (machineInv a b) (vdbeInv a b) := by
  exact ⟨live, machine_steps a b, abstract_steps⟩

theorem complete (db : Database) (a : Option Int32) (b : Int32) :
    let events := (a.toList ++ [b]).map intRow ++ [.halt 0]
    ∃ d t, Walk (Edge native) (entry a b) events d ∧
      Walk (Next db (program a b)) State.initial events t ∧
      machineInv a b .done d ∧ vdbeInv a b .done t := by
  let P := jointPhase (machineInv a b) (vdbeInv a b)
  let K := jointWalk (Edge native) (Next db (program a b))
    (fun d t => machineInv a b .done d ∧ vdbeInv a b .done t)
  have sim := simulation db a b
  have suffix (l : Phase) (edge : Edge (plan a b) l (intRow b) .last) :
      Semantics.Continuation.Triple K (P l [intRow b, .halt 0]) (P .done []) := by
    have row : Semantics.Continuation.Triple K (P l [intRow b, .halt 0]) (P .last [.halt 0]) :=
      joint_row sim.machine sim.abstractStep edge
    exact row.seq (joint_halt sim.machine sim.abstractStep rfl)
  let events := (a.toList ++ [b]).map intRow ++ [.halt 0]
  have query : Semantics.Continuation.Triple K (P .ready events) (P .done []) := by
    cases a with
    | none => exact suffix .ready rfl
    | some k =>
      have first : Semantics.Continuation.Triple K (P .ready [intRow k, intRow b, .halt 0])
          (P .first [intRow b, .halt 0]) := joint_row sim.machine sim.abstractStep rfl
      exact first.seq (suffix .first rfl)
  apply query (entry a b, State.initial, events) ⟨rfl, rfl, rfl⟩
  rintro ⟨d, t, es⟩ ⟨hd, ht, rfl⟩
  exact ⟨d, t, .nil d, .nil t, hd, ht⟩

private theorem two_start (a b : Int32) :
    ∃ r, Edge native (twoInitial a b) (intRow a) r ∧ observeCall r = yielded true a ∧
      (native r).map Prod.fst = some (intRow b) := by
  obtain ⟨r, run, obs, saved⟩ := first_call a b
  obtain ⟨u, step, _⟩ := next_row saved
  refine ⟨r, row_edge run (by decide +kernel) obs, obs, ?_⟩
  rw [show native r = some (intRow b, u) from step]
  rfl

theorem observation_insufficient (a : Int32) :
    ∃ r s, Edge native (twoInitial a 0) (intRow a) r ∧
      Edge native (twoInitial a 1) (intRow a) s ∧ observeCall r = observeCall s ∧
      (native r).map Prod.fst ≠ (native s).map Prod.fst := by
  obtain ⟨r, first, obs, next⟩ := two_start a 0
  obtain ⟨s, first', obs', next'⟩ := two_start a 1
  refine ⟨r, s, first, first', obs.trans obs'.symm, ?_⟩
  rw [next, next']
  decide +kernel

theorem observe_query (k : Int32) : observeQuery false k = some (expectedQuery k) := by
  obtain ⟨r, row, ro, saved⟩ := single_call k
  obtain ⟨c, col, co, saved'⟩ := column_call saved
  obtain ⟨d, done, dobs⟩ := last_call saved'
  change runCall false .stepRow (initial false k) = some r at row
  change runCall false .stepDone c = some d at done
  simp [observeQuery, runQuery, row, col, done, ro, co, dobs, yielded, expectedQuery,
    Observation.expected]

end Silmaril.Proofs.Elf.Corpus.SqliteSelectConst.Resume
