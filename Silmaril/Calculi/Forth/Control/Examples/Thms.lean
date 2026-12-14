module

public import Silmaril.Calculi.Forth.Control.Examples.Defs
public import Silmaril.Calculi.Forth.Control.Institution.Thms
import Silmaril.Proofs.Calculi.Forth.Control.Examples

/-! # Recursion, composition, invalid inputs and insufficient fuel -/

public section
namespace Silmaril.Calculi.Forth.Control.Examples

open ForspControlCategory (Bounded Port link)
open Silmaril.Isotope.LambdaSSA.Semantics (Env)

theorem countdown_exact {rel : Spec Nat Unit Nat} (h : Exact rel readInput polls)
    (n s : Nat) (xs : List (Cell Nat)) (out : Store Nat Nat) :
    Effects.Exec rules rel (.start (entry countdown) (.val (.atom n) :: xs) s) (.ok out) ↔
      out = ⟨.jump 1 (.pair (.atom 0) (.atom n)) :: xs, s + n + 1⟩ :=
  Proofs.countdown_exact h n s xs out

variable {α W : Type} {input : Env α} {instr : Instr α Unit W} {rel : Spec α Unit W}

theorem bounded_countdown : Bounded input instr (fun _ : Fin 1 => countdown) 2 :=
  Proofs.bounded_countdown

theorem bounded_finish : Bounded input instr finish 1 := Proofs.bounded_finish

/-- This comparison works even for a nondeterministic poll. -/
theorem pipeline (h : Exact rel input instr) (xs : List (Cell α)) (z : Port α W 1) (out : Store α W) :
    Effects.Exec rules rel (.start (compile (link (fun _ : Fin 1 => countdown) finish))
      (frame xs z).stack z.2.2) (.ok out) ↔
    Effects.Exec rules rel (.start (compile (fun _ : Fin 1 => countdown) ++ compile finish)
      (frame xs z).stack z.2.2) (.ok out) :=
  compile_link h bounded_countdown bounded_finish xs z out

/- Executable checks also inspect faults and budgets. The result of the
second stage distinguishes the ambient 42 from the original argument. -/

theorem preserves_tail : execute (entry countdown) [.val (.atom 3), .flag false] =
  some (.ok ⟨[.jump 1 (.pair (.atom 0) (.atom 3)), .flag false], 14⟩) := rfl

theorem appended : execute (compile (fun _ : Fin 1 => countdown) ++ compile finish) [.jump 0 (.atom 2)] =
  some (.ok ⟨[.jump 0 (.pair (.pair (.atom 0) (.atom 2)) (.atom 42))], 13⟩) := rfl

theorem linked : execute (compile (link (fun _ : Fin 1 => countdown) finish)) [.jump 0 (.atom 2)] =
  some (.ok ⟨[.jump 0 (.pair (.pair (.atom 0) (.atom 2)) (.atom 42))], 13⟩) := rfl

theorem bad_pair : execute (openCode (term (.let₂ .unit (.var 0)))) [] =
  some (.error .invalidOperand ⟨[.val .unit, .frame []], 10⟩) := rfl

theorem abort_after_effect : execute (openCode (term (.abort (.op () (.var 0))))) [] =
  some (.error .invalidOperand ⟨[.val (.inr (.atom 41)), .frame []], 11⟩) := rfl

theorem bad_port : execute (compile finish) [.jump 2 .unit] =
  some (.error .invalidOperand ⟨[.jump 0 .unit, .frame []], 10⟩) := rfl

theorem short_budget :
    (Effects.run rules (handler readInput poll) 4 (.start (entry countdown) [.val (.atom 3)] 10)).isRight = true := rfl

end Silmaril.Calculi.Forth.Control.Examples
