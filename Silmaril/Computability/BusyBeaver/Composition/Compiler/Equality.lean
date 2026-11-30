module

public import Mathlib.Computability.TuringMachine.StackTuringMachine

public section

namespace Silmaril.Computability.BusyBeaver.Composition.Compiler

open Turing

variable {K Γ Λ σ : Type}
variable [DecidableEq Γ] [DecidableEq Λ] [DecidableEq σ] [Fintype Γ] [Fintype σ]
/-- Compare single-tape statements, evaluating function fields over finite domains. -/
def tm1Eq (a b : TM1.Stmt Γ Λ σ) : Decidable (a = b) := by
  cases a <;> cases b <;> try (refine isFalse ?_; intro h; cases h; done)
  case move.move d s e t =>
    letI := tm1Eq s t
    exact decidable_of_iff (d = e ∧ s = t) (by simp)
  case write.write f s g t =>
    letI := tm1Eq s t
    exact decidable_of_iff (s = t ∧ f = g) (by simp [and_comm])
  case load.load f s g t =>
    letI := tm1Eq s t
    exact decidable_of_iff (s = t ∧ f = g) (by simp [and_comm])
  case branch.branch f sl sr g tl tr =>
    letI := tm1Eq sl tl
    letI := tm1Eq sr tr
    exact decidable_of_iff (sl = tl ∧ sr = tr ∧ f = g) (by
      rw [TM1.Stmt.branch.injEq]
      exact ⟨fun ⟨l, r, h⟩ => ⟨h, l, r⟩, fun ⟨h, l, r⟩ => ⟨l, r, h⟩⟩)
  case goto.goto f g =>
    exact decidable_of_iff (f = g) (by simp)
  case halt.halt => exact isTrue rfl
termination_by structural a

variable [DecidableEq K]
private def tm2Eq (a b : TM2.Stmt (fun _ : K => Γ) Λ σ) : Decidable (a = b) := by
  cases a <;> cases b <;> try (refine isFalse ?_; intro h; cases h; done)
  case push.push k f s l g t =>
    by_cases h : k = l
    · subst l
      letI := tm2Eq s t
      exact decidable_of_iff (f = g ∧ s = t) (by simp [TM2.Stmt.push.injEq, heq_eq_eq])
    · exact isFalse (fun eq => h (TM2.Stmt.push.inj eq).1)
  case peek.peek k f s l g t =>
    by_cases h : k = l
    · subst l
      letI := tm2Eq s t
      exact decidable_of_iff (f = g ∧ s = t) (by simp [TM2.Stmt.peek.injEq, heq_eq_eq])
    · exact isFalse (fun eq => h (TM2.Stmt.peek.inj eq).1)
  case pop.pop k f s l g t =>
    by_cases h : k = l
    · subst l
      letI := tm2Eq s t
      exact decidable_of_iff (f = g ∧ s = t) (by simp [TM2.Stmt.pop.injEq, heq_eq_eq])
    · exact isFalse (fun eq => h (TM2.Stmt.pop.inj eq).1)
  case load.load f s g t =>
    letI := tm2Eq s t
    exact decidable_of_iff (f = g ∧ s = t) (by simp)
  case branch.branch f sl sr g tl tr =>
    letI := tm2Eq sl tl
    letI := tm2Eq sr tr
    exact decidable_of_iff (f = g ∧ sl = tl ∧ sr = tr) (by simp)
  case goto.goto f g =>
    exact decidable_of_iff (f = g) (by simp)
  case halt.halt => exact isTrue rfl
termination_by structural a

private def actionEq {k : K} (a b : TM2to1.StAct K (fun _ => Γ) σ k) :
    Decidable (a = b) := by
  cases a <;> cases b <;> try (refine isFalse ?_; intro h; cases h; done)
  all_goals rename_i f g; exact decidable_of_iff (f = g) (by simp)

/-- Compare the compiler's stack traversal labels and their continuations. -/
def labelEq (a b : TM2to1.Λ' K (fun _ => Γ) Λ σ) : Decidable (a = b) := by
  cases a <;> cases b <;> try (refine isFalse ?_; intro h; cases h; done)
  case normal.normal x y => exact decidable_of_iff (x = y) (by simp)
  case ret.ret s t =>
    letI := tm2Eq s t
    exact decidable_of_iff (s = t) (by simp)
  case go.go k f s l g t =>
    by_cases h : k = l
    · subst l
      letI := actionEq f g
      letI := tm2Eq s t
      exact decidable_of_iff (f = g ∧ s = t) (by simp [TM2to1.Λ'.go.injEq, heq_eq_eq])
    · exact isFalse (fun eq => h (TM2to1.Λ'.go.inj eq).1)

end Silmaril.Computability.BusyBeaver.Composition.Compiler
