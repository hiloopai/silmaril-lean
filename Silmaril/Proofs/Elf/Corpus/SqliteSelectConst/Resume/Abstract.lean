module

public import Silmaril.Elf.Corpus.SqliteSelectConst.Resume.Defs

public section

namespace Silmaril.Proofs.Elf.Corpus.SqliteSelectConst.Resume

open Silmaril.Elf.Corpus.SqliteSelectConst.Resume
open Silmaril.Formats.Sqlite.Vdbe Silmaril.Formats.Sqlite.Vdbe.Boundary

variable {db : Database} {a : Option Int32} {b : Int32}

theorem live {l : Phase} {s : State} (h : vdbeInv a b l s) (active : s.halted = none) :
    (plan a b l).isSome := by
  cases l with
  | ready => cases a <;> rfl
  | first | last => rfl
  | done => simp [vdbeInv, active] at h

theorem abstract_steps : Implements (plan a b) (vdbeInv a b) (Next db (program a b)) := by
  intro l s e l' inv edge
  cases l with
  | ready =>
    change s = State.initial at inv
    subst s
    cases a with
    | none =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj edge)
      let t := ((State.initial.jump 1).write 1 (.integer b.toInt64)).advance
      refine ⟨(t.emit 1 1).advance, ?_, rfl, rfl, rfl, rfl⟩
      exact .silent (t := State.initial.jump 4) rfl rfl
        (.silent (t := State.initial.jump 1) rfl rfl (.silent (t := t) rfl rfl (.emit rfl rfl)))
    | some k =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj edge)
      let t := ((State.initial.jump 4).write 1 (.integer k.toInt64)).advance
      refine ⟨(t.emit 1 1).advance, ?_, k, rfl, rfl, rfl, rfl, rfl⟩
      exact .silent (t := State.initial.jump 4) rfl rfl (.silent (t := t) rfl rfl (.emit rfl rfl))
  | first =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj edge)
    obtain ⟨k, rfl, pc, active, _, rows⟩ := inv
    obtain ⟨pos, regs, cursors, history, halted⟩ := s
    cases pc
    cases active
    cases rows
    let s : State := ⟨6, regs, cursors, [[.integer k.toInt64]], none⟩
    let t := ((s.jump 1).write 1 (.integer b.toInt64)).advance
    refine ⟨(t.emit 1 1).advance, ?_, rfl, rfl, rfl, rfl⟩
    exact .silent (t := s.jump 1) rfl rfl (.silent (t := t) rfl rfl (.emit rfl rfl))
  | last =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj edge)
    obtain ⟨pc, active, reg, rows⟩ := inv
    refine ⟨{ s with halted := some 0 }, ?_, pc, rfl, reg, rows⟩
    cases s
    cases pc
    cases active
    cases a <;> exact .emit rfl rfl
  | done => cases edge

end Silmaril.Proofs.Elf.Corpus.SqliteSelectConst.Resume
