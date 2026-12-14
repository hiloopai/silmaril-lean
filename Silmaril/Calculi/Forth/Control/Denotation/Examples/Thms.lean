module

public import Silmaril.Calculi.Forth.Control.Denotation.Examples.Defs
public import Silmaril.Calculi.Forth.Control.Denotation.Thms
import Silmaril.Proofs.Calculi.Forth.Control.Denotation.Examples

/-! # Infinite and stateful behavior of compiled λSSA programs -/

public section
namespace Silmaril.Calculi.Forth.Control.Denotation.Examples

open Elgot Isotope Isotope.LambdaSSA.Semantics
open Interaction (request)
open scoped Elgot.Nondet
open Control.Examples (countdown)

variable {α W : Type} (input : Env α) (xs : List (Cell α)) (w : W)

/-- The same equation applies after every reply, so the next request
is always visible and carries the previous reply. -/
theorem reactive_tree (x : Value α) :
    folded input request (entry reactive) ⟨.val x :: xs, w⟩ =
      ITree.vis (.call () x) fun y =>
        folded input request (entry reactive) ⟨.val y :: xs, w⟩ := by
  simp only [entry_tree]
  rw [Proofs.reactive_source input x, ITree.vis_bind]

theorem silent_tree (x : Value α) :
    folded input request (entry silent) ⟨.val x :: xs, w⟩ = ITree.diverge := by
  rw [entry_tree, Proofs.silent_source, ITree.diverge_bind]

/-- The call remains visible even though every reply leads to silent divergence. -/
theorem abort_tree :
    folded input request (openCode (term (.abort (.op () (.var 0))))) ⟨xs, w⟩ =
      ITree.vis (.call () (input 0)) (fun _ => ITree.diverge) := by
  rw [term_tree]
  simp [Interaction.term, request, -bind_pure_comp]

/-- The executable handler reports a fault that the minimal relation omits. -/
theorem abort_handlers {Φ : Type} (f : Op α Φ W) (rel : Instr α Φ W) (s : Store α W) :
    handler input f (.stack .abort) s = .error .invalidOperand s ∧
    ∀ r, ¬ r ∈ₘ minimal input (powerset rel) (.stack .abort) s := by
  refine ⟨rfl, fun r => ?_⟩
  simp [mem_minimal, spec, structural, Stack.apply]

universe v

/-- The final poll of zero also increments the world. Label one escapes
the CFG, and the original argument is still available at the last poll. -/
theorem countdown_eq {m : Type → Type v} [Monad m] [LawfulMonad m] [Iterate m] [LawfulElgotMonad m]
    (input : Env Nat) (n s : Nat) (xs : List (Cell Nat)) :
    Forth.Denotation.code rules (minimal input (pollM (m := m)))
      (compile (fun _ : Fin 1 => countdown)) ⟨.jump 0 (.atom n) :: xs, s⟩ =
      pure (.ok ⟨.jump 1 (.pair (.atom 0) (.atom n)) :: xs, s + n + 1⟩) := by
  refine (compile_eq input (pollM (m := m)) (fun _ : Fin 1 => countdown) 0 (.atom n) xs s).trans ?_
  rw [Proofs.countdown_source]
  simp [tagged]

end Silmaril.Calculi.Forth.Control.Denotation.Examples
