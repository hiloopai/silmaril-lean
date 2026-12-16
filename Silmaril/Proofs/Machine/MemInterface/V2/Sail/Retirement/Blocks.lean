module

public import Silmaril.Machine.MemInterface.V2.Sail.Retirement.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.Retirement.Effects

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.Retirement.Proofs

open Silmaril.X86.MemoryModel.Tso
open Silmaril.X86.Bir9 (Block Env Stmt runStmts)
open Silmaril.X86.Ext (leValue leBytes loadN storeN)
open V2.X86 V2.X86.Bridge

open MachineIR (State Code checkedStep)

variable {code : Code} {s t : State} {b : Block} {v : Env}

theorem block_of_checked (cov : symbolic code) (h : checkedStep code s = .ok (.ok t)) :
    ∃ b v, admitted code s b ∧ runStmts b.stmts (entry s) = .ok v ∧ retire s b v = t := by
  unfold checkedStep MachineIR.checkedWith at h
  cases row : code s.cpu.core.rip with
  | none => simp [row] at h
  | some r =>
    obtain ⟨b, hb⟩ := cov _ _ row
    cases fetch : MachineIR.fetch s with
    | error => simp [row, fetch] at h
    | ok data =>
      rcases data with ⟨i, bs⟩
      by_cases same : r.bytes = bs
      · subst bs
        by_cases valid : MachineIR.validate r.bytes r.op
        · simp only [row, fetch, ne_eq, not_true_eq_false, ↓reduceIte, valid, Except.ok.injEq] at h
          rw [hb] at h
          change s.summary (b.run _ _) = .ok t at h
          unfold Silmaril.X86.Bir9.Block.run at h
          cases run : runStmts b.stmts (entry s) with
          | error f => cases f <;> simp [entry] at run <;> simp [run, MachineIR.State.summary,
              Silmaril.X86.Bir9.Fault.toX] at h
          | ok v =>
            refine ⟨b, v, ⟨r, i, row, fetch, valid, hb⟩, run, ?_⟩
            simp [entry] at run
            simpa [run, MachineIR.State.summary, retire] using h
        · simp [row, fetch, valid] at h
      · simp [row, fetch, same] at h

theorem checked_of_block (ok : admitted code s b) (h : runStmts b.stmts (entry s) = .ok v) :
    checkedStep code s = .ok (.ok (retire s b v)) := by
  obtain ⟨r, i, row, fetch, valid, hb⟩ := ok
  simp only [checkedStep, MachineIR.checkedWith, row, fetch, ne_eq, not_true_eq_false,
    ↓reduceIte, valid]
  simp [entry] at h
  simp [MachineIR.Op.eval, hb, Silmaril.X86.Bir9.Block.run, h, MachineIR.State.summary, retire]

private def reaches (code : Code) (x y : Cursor) : Prop :=
  ∃ es, Visible.Runs (program code).schedule x es y ∧
    Execution SCStep (heap x.memory) es (heap y.memory)

private theorem prepend {x y z : Cursor} (st : Private code x y) (eq : x.memory = y.memory)
    (tail : reaches code y z) : reaches code x z := by
  obtain ⟨es, ⟨zs, ctrl, word⟩, mem⟩ := tail
  exact ⟨es, ⟨.silent () :: zs, .stepL st ctrl, word⟩, by rwa [eq]⟩

private theorem statements {k : Nat} {todo : List Stmt} {out : Env} {z : Cursor}
    (run : runStmts todo v = .ok out) (endpt : reaches code (.boundary k (retire s b out)) z) :
    reaches code (.inside k s b todo v) z := by
  induction todo generalizing v with
  | nil => cases run; exact prepend .leave rfl endpt
  | cons st todo ih =>
    cases eq : st.run v with
    | error => simp [runStmts, eq] at run
    | ok v' =>
      have tail := ih (v := v') (by simpa [runStmts, eq] using run)
      rcases extract eq with pureStep | ⟨e, eff, hs⟩
      · exact prepend (.compute pureStep eq) (stays eq pureStep).symm tail
      · obtain ⟨es, ⟨zs, ctrl, word⟩, mem⟩ := tail
        obtain ⟨cmd, r, obs⟩ := offers eff
        exact ⟨e :: es, ⟨.effect () e :: zs,
          .stepL ⟨cmd, r, ⟨e, obs, .data eff⟩, obs⟩ ctrl, congrArg (List.cons e) word⟩,
          .cons hs mem⟩

theorem lower {k : Nat} (cov : symbolic code)
    (h : MachineIR.run (checkedStep code) k s = .ok (.ok t)) :
    ∃ es, RaceLadder.Runs .sc (program code) (.boundary k s) (.boundary 0 t)
      (heap s.memory) es (heap t.memory) := by
  suffices reaches code (.boundary k s) (.boundary 0 t) by
    obtain ⟨es, ctrl, mem⟩ := this
    exact ⟨es, (Visible.sc_iff ..).mpr ⟨ctrl, mem⟩⟩
  induction k generalizing s with
  | zero => cases h; exact ⟨[], ⟨[], .refl, rfl⟩, .nil _⟩
  | succ k ih =>
    cases eq : checkedStep code s with
    | error => simp [MachineIR.run, eq] at h
    | ok result =>
      cases result with
      | error => simp [MachineIR.run, eq] at h
      | ok s' =>
        have tail := ih (s := s') (by simpa [MachineIR.run, eq] using h)
        obtain ⟨b, out, valid, run, rfl⟩ := block_of_checked cov eq
        exact prepend (.enter valid) rfl (statements run tail)

end Silmaril.Machine.MemInterface.V2.Sail.Retirement.Proofs
