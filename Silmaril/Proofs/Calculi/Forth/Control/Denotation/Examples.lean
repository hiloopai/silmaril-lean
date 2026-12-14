module

public import Silmaril.Calculi.Forth.Control.Denotation.Examples.Defs

/-! # Source calculations for compiler agreement examples -/

public section
namespace Silmaril.Calculi.Forth.Control.Denotation.Examples.Proofs

open Elgot Isotope Isotope.LambdaSSA.Semantics
open Interaction (Transfer BlockInput splitTransfer request)
open Control.Examples (countdown)

variable {α : Type}

private def next (p : BlockInput α 1) :
    ITree.Tree (Interaction.Event Unit α) (Transfer α ⊕ BlockInput α 1) :=
  ITree.vis (.call () p.2) fun y => pure (.inr (0, y))

private theorem reactive_eq (env : Env α) (x : Value α) :
    Interaction.region request (extend env x) reactive = iter next (0, x) := by
  simp [reactive, Interaction.region, Interaction.term, splitTransfer, request, -bind_pure_comp]
  rfl

theorem reactive_source (env : Env α) (x : Value α) :
    Interaction.region request (extend env x) reactive =
      ITree.vis (.call () x) fun y => Interaction.region request (extend env y) reactive := by
  simp only [reactive_eq]
  rw [congrFun (LawfulElgotMonad.fixpoint next) (0, x)]
  simp [next]

theorem silent_source (env : Env α) (x : Value α) :
    Interaction.region request (extend env x) silent = ITree.diverge := by
  simp [silent, Interaction.region, Interaction.term, splitTransfer]
  exact ITree.iterate_pure_loop (fun p : BlockInput α 1 => (0, p.2)) _

universe v
variable {m : Type → Type v} [Monad m] [LawfulMonad m] [Iterate m] [LawfulElgotMonad m]

private noncomputable def countStep (env : Env Nat) (p : BlockInput Nat 1) :
    StateT Nat m (Transfer Nat ⊕ BlockInput Nat 1) :=
  Erasure.region bad bad pollM (extend env p.2) (Control.Examples.blocks p.1) >>=
    fun out => pure (splitTransfer 1 out)

private theorem iter_count (env : Env Nat) (n s : Nat) :
    (iter (countStep (m := m) env) (0, .atom n)).run s =
      pure ((1, .pair (.atom 0) (env 0)), s + n + 1) := by
  induction n generalizing s with
  | zero =>
    rw [congrFun (LawfulElgotMonad.fixpoint (countStep env)) (0, .atom 0)]
    have h : (pollM (m := m) () (.atom 0)).run s = pure (.inl .unit, s + 1) := rfl
    simp [countStep, Control.Examples.blocks, Erasure.region, Erasure.term, h, splitTransfer]
  | succ n ih =>
    rw [congrFun (LawfulElgotMonad.fixpoint (countStep env)) (0, .atom (n + 1))]
    have h : (pollM (m := m) () (.atom (n + 1))).run s = pure (.inr (.atom n), s + 1) := rfl
    simp [countStep, Control.Examples.blocks, Erasure.region, Erasure.term, h, splitTransfer, ih]
    rw [Nat.add_right_comm s 1 n, Nat.add_assoc s n 1]

theorem countdown_source (env : Env Nat) (n s : Nat) :
    (Erasure.region bad bad (pollM (m := m)) (extend env (.atom n)) countdown).run s =
      pure ((1, .pair (.atom 0) (.atom n)), s + n + 1) := by
  simp only [countdown, Erasure.region, Erasure.term, pure_bind, extend_zero]
  change (iter (countStep (extend env (.atom n))) (0, .atom n)).run s = _
  exact iter_count (extend env (.atom n)) n s

end Silmaril.Calculi.Forth.Control.Denotation.Examples.Proofs
