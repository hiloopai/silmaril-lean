module

public import Silmaril.Computability.BusyBeaver.Composition.Compiler.Defs
import Silmaril.Proofs.Computability.BusyBeaver.Composition.Simulation
import Silmaril.Computability.BusyBeaver.Thms

public section

namespace Silmaril.Computability.BusyBeaver.Composition.Compiler.Proofs

open Turing Function Relation

variable {L A : Type} [Inhabited L] [Inhabited A] (m : TM0.Machine A L) (marker : A)

private theorem step_back (c : Config (Control L) A) (k : L) (h : c.state = .back k) :
    (blankMachine m marker).step c = some ⟨.read k, c.head - 1, c.tape.move .left⟩ := by
  simp [Machine.step, blankMachine, h]

private theorem boot_steps :
    (blankMachine m marker).runFrom 2 Machine.initial =
      some (boundary (TM0.init [marker] : TM0.Cfg A L) 0) := by
  rw [show (2 : Nat) = (0 + 1) + 1 by rfl, Machine.runFrom_succ]
  change ((some (⟨.back (default : L), 1, ((default : Tape A).write marker).move .right⟩ :
    Config (Control L) A )).bind (fun c => ((blankMachine m marker).step c).bind
      (fun d => some d))) = _
  rw [Option.bind, step_back m marker _ default rfl]
  simp only [Option.bind, Tape.move_right_left]
  rfl

private theorem boundary_halts (c : TM0.Cfg A L) (head : Int) (h : TM0.step m c = none) :
    (blankMachine m marker).step (boundary c head) = none := by
  rcases c with ⟨l, tape⟩
  have hm : m l tape.head = none := by simpa [TM0.step] using h
  simp [Machine.step, blankMachine, boundary, hm]

/-- Each successful TM0 transition takes one or two Busy Beaver steps at instruction boundaries. -/
theorem boundary_steps (c d : TM0.Cfg A L) (head : Int) (h : TM0.step m c = some d) :
    ∃ cost nextHead, 0 < cost ∧ cost ≤ 2 ∧
      (blankMachine m marker).runFrom cost (boundary c head) = some (boundary d nextHead) := by
  rcases c with ⟨l, tape⟩
  change (m l tape.head).map _ = some d at h
  obtain ⟨⟨k, cmd⟩, hm, rfl⟩ := Option.map_eq_some_iff.mp h
  cases cmd with
  | move dir =>
    refine ⟨1, (match dir with | .left => head - 1 | .right => head + 1), by decide, by decide, ?_⟩
    cases dir <;> simp [Machine.runFrom_succ, Machine.step, blankMachine, boundary, hm]
  | write a =>
    refine ⟨2, head, by decide, by decide, ?_⟩
    rw [Machine.runFrom_succ]
    have first : (blankMachine m marker).step (boundary ⟨l, tape⟩ head) =
        some ⟨.back k, head + 1, (tape.write a).move .right⟩ := by
      simp [Machine.step, blankMachine, boundary, hm]
    rw [first, Option.bind]
    rw [show (1 : Nat) = 0 + 1 by rfl, Machine.runFrom_succ, step_back m marker _ k rfl]
    simp [boundary]

private theorem reaches_of_runFrom {Q : Type} (M : Machine Q A) {c d : Config Q A} {k : Nat}
    (h : M.runFrom k c = some d) : StateTransition.Reaches M.step c d := by
  induction k generalizing d with
  | zero =>
    cases Option.some.inj h
    exact ReflTransGen.refl
  | succ k ih =>
    rw [M.runFrom_succ_last] at h
    obtain ⟨e, he, hd⟩ := Option.bind_eq_some_iff.mp h
    exact (ih he).tail hd

private theorem reaches₁_of_runFrom {Q : Type} (M : Machine Q A) {c d : Config Q A} {k : Nat}
    (hk : 0 < k) (h : M.runFrom k c = some d) : StateTransition.Reaches₁ M.step c d := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  rw [M.runFrom_succ] at h
  obtain ⟨e, he, hd⟩ := Option.bind_eq_some_iff.mp h
  exact TransGen.head' he (reaches_of_runFrom M hd)

private theorem blankMachine_respects :
    StateTransition.Respects (TM0.step m) (blankMachine m marker).step
      (fun c b => ∃ head, b = boundary c head) := by
  rintro c b ⟨head, rfl⟩
  cases e : TM0.step m c with
  | none => exact boundary_halts m marker c head e
  | some d =>
    obtain ⟨cost, nextHead, hpos, _, hr⟩ := boundary_steps m marker c d head e
    exact ⟨_, ⟨nextHead, rfl⟩, reaches₁_of_runFrom (blankMachine m marker) hpos hr⟩

theorem boundary_dom (word : List A) :
    ((blankMachine m marker).haltTimeFrom (boundary (TM0.init word) 0)).Dom ↔
      (TM0.eval m word).Dom := by
  rw [← Composition.Proofs.machine_eval_dom]
  exact StateTransition.tr_eval_dom (blankMachine_respects m marker) ⟨0, rfl⟩

theorem blankMachine_dom :
    (blankMachine m marker).haltTime.Dom ↔ (TM0.eval m [marker]).Dom := by
  change ((blankMachine m marker).haltTimeFrom Machine.initial).Dom ↔ _
  rw [← Composition.Proofs.machine_eval_dom,
    StateTransition.reaches_eval (reaches_of_runFrom _ (boot_steps m marker)),
    Composition.Proofs.machine_eval_dom]
  exact boundary_dom m marker [marker]

private theorem boundary_run (c d : TM0.Cfg A L) (head : Int)
    (steps : Nat) (h : tm0Run m steps c = some d) :
    ∃ cost nextHead, cost ≤ 2 * steps ∧
      (blankMachine m marker).runFrom cost (boundary c head) = some (boundary d nextHead) := by
  induction steps generalizing d with
  | zero =>
    cases Option.some.inj h
    exact ⟨0, head, by omega, rfl⟩
  | succ steps ih =>
    have unfoldRun : tm0Run m (steps + 1) c = (tm0Run m steps c).bind (TM0.step m) := by
      simp [tm0Run, iterate_succ_apply']
    rw [unfoldRun] at h
    obtain ⟨e, he, hd⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨cost, pos, hcost, hrun⟩ := ih e he
    obtain ⟨extra, pos', _, hextra, hnext⟩ := boundary_steps m marker e d pos hd
    exact ⟨cost + extra, pos', by omega, by
      rw [Machine.runFrom_add, hrun]
      exact hnext⟩

theorem blankMachine_halt_bound (steps : Nat) (c : TM0.Cfg A L)
    (hr : tm0Run m steps (TM0.init [marker]) = some c) (ht : TM0.step m c = none) :
    ∃ t ≤ 2 * steps + 3, (blankMachine m marker).FirstHalt t := by
  obtain ⟨cost, pos, hcost, hrun⟩ := boundary_run m marker _ _ 0 steps hr
  refine ⟨2 + cost + 1, by omega, boundary c pos, ?_, boundary_halts m marker c pos ht⟩
  rw [Machine.runFrom_add, boot_steps]
  exact hrun

end Silmaril.Computability.BusyBeaver.Composition.Compiler.Proofs
