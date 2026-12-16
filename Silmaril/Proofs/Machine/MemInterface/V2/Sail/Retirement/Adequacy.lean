module

public import Silmaril.Machine.MemInterface.V2.Sail.Retirement.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.Retirement.Blocks
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.Retirement.Effects

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.Retirement.Proofs

open Silmaril.X86.MemoryModel.Tso
open Silmaril.X86.Bir9 (Block Env Stmt runStmts)
open Silmaril.X86.Ext (leValue leBytes loadN storeN)
open V2.X86 V2.X86.Bridge

open MachineIR (State Code checkedStep)

variable {code : Code} {s t : State} {x y : Cursor} {es : List (XEvent Unit)} {u : Mem}
  {k : Nat} {b : RaceLadder.Model} {p : RaceUB.Policy}

/-- Completion of the remaining statements and bounded instruction suffix. -/
private def residual (code : Code) (t : State) : Cursor → Prop
  | .boundary k s => MachineIR.run (checkedStep code) k s = .ok (.ok t)
  | .inside k s a todo v =>
      ∃ out, runStmts todo v = .ok out ∧ MachineIR.run (checkedStep code) k (retire s a out) = .ok (.ok t)

private theorem private_pull (st : Private code x y) :
    y.memory = x.memory ∧ (residual code t y → residual code t x) := by
  cases st with
  | enter ok =>
    refine ⟨rfl, ?_⟩
    rintro ⟨v, run, tail⟩
    simpa [residual, MachineIR.run, checked_of_block ok run] using tail
  | compute pureStep run =>
    refine ⟨stays run pureStep, ?_⟩
    rintro ⟨out, hs, ht⟩
    exact ⟨out, by simpa [runStmts, run] using hs, ht⟩
  | leave => exact ⟨rfl, fun h => ⟨_, rfl, h⟩⟩

private theorem issue_pull {e : XEvent Unit} (st : Issue x e y) (h : SCStep (heap x.memory) e u) :
    heap y.memory = u ∧ (residual code t y → residual code t x) := by
  cases st with
  | data eff =>
    obtain ⟨run, eq⟩ := recover eff h
    refine ⟨eq, ?_⟩
    rintro ⟨out, hs, ht⟩
    exact ⟨out, by simpa [runStmts, run] using hs, ht⟩

private theorem unique {t : Unit} {cmd : Cmd x86Config} {r : Reply x86Config cmd}
    {e f : XEvent Unit} (h : Control.Observes t cmd r e) (g : Control.Observes t cmd r f) :
    e = f := by cases h <;> cases g <;> rfl

private theorem pull {zs : List (Control.Tick Unit (XEvent Unit))}
    (ctrl : (program code).schedule.MTr x zs y)
    (mem : Execution SCStep (heap x.memory) (Visible.events zs) u)
    (endpt : residual code t y) : u = heap y.memory ∧ residual code t x := by
  induction ctrl with
  | refl => cases mem; exact ⟨rfl, endpt⟩
  | @stepL a z b zs c st _ ih =>
    cases z with
    | env => change a = b at st; subst a; exact ih mem endpt
    | silent _ =>
      obtain ⟨same, back⟩ := private_pull (t := t) st
      obtain ⟨hu, next⟩ := ih (by rw [same]; exact mem) endpt
      exact ⟨hu, back next⟩
    | effect _ e =>
      obtain ⟨_, _, ⟨_, obs, step⟩, obs'⟩ := st
      rw [unique obs obs'] at step
      cases mem with
      | cons hs tail =>
        obtain ⟨same, back⟩ := issue_pull (code := code) (t := t) step hs
        obtain ⟨hu, next⟩ := ih (by rw [same]; exact tail) endpt
        exact ⟨hu, back next⟩

theorem no_fault : ¬ RaceLadder.Fault b p (program code) x u := by
  intro hit
  obtain ⟨_, _, _, _, _, _, _, det⟩ := RaceLadder.fault_to_conflict hit
  obtain ⟨_, _, _, _, _, bad⟩ := (RaceUB.detects_iff ..).mp det
  exact bad (RaceUB.hb_same_thread _ (Subsingleton.elim _ _))

theorem lift (h : RaceLadder.Checked b p (program code) (.boundary k s) (.boundary 0 t)
    (heap s.memory) es u) : MachineIR.run (checkedStep code) k s = .ok (.ok t) ∧ u = heap t.memory := by
  have sc := (RaceLadder.checked_iff_sc_of_no_conflict no_fault).mp h
  obtain ⟨⟨zs, ctrl, rfl⟩, mem⟩ := (Visible.sc_iff ..).mp sc
  obtain ⟨eq, hr⟩ := pull (t := t) ctrl mem rfl
  exact ⟨hr, eq⟩

theorem run_iff (cov : symbolic code) :
    MachineIR.run (checkedStep code) k s = .ok (.ok t) ∧ u = heap t.memory ↔
      ∃ es, RaceLadder.Runs b (program code) (.boundary k s) (.boundary 0 t) (heap s.memory) es u := by
  constructor
  · rintro ⟨h, rfl⟩
    obtain ⟨es, sc⟩ := lower cov h
    exact ⟨es, RaceLadder.sc_to_base sc⟩
  · rintro ⟨es, h⟩
    exact lift (p := .conflict) (RaceLadder.base_to_checked h)

theorem ssa_iff (table : MachineIR.Table) (cov : symbolic (MachineIR.lookup table))
    (env : Isotope.LambdaSSA.Semantics.Env MachineIR.SSA.Datum) (head : env 0 = .atom (.state s)) :
    Isotope.LambdaSSA.Semantics.Tm.Eval MachineIR.SSA.instr env (MachineIR.SSA.program table k)
      () (.inl (.atom (.state t))) () ↔
      ∃ es, RaceLadder.Runs b (program (MachineIR.lookup table)) (.boundary k s) (.boundary 0 t)
        (heap s.memory) es (heap t.memory) := by
  rw [MachineIR.SSA.program_iff _ _ _ _ head, ← run_iff cov]
  cases MachineIR.run (checkedStep (MachineIR.lookup table)) k s with
  | error => simp [MachineIR.SSA.result]
  | ok res => cases res <;> simp [MachineIR.SSA.result, eq_comm]

end Silmaril.Machine.MemInterface.V2.Sail.Retirement.Proofs
