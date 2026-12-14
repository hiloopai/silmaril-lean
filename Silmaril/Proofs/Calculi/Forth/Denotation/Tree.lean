module

public import Silmaril.Calculi.Forth.Denotation.Tree.Defs

/-! # Small tree observations and fusion of the independent event fold -/

public section
namespace Silmaril.Calculi.Forth.Denotation.Proofs

open Effects Elgot
open ITree.Interpret (fold)

universe v
variable {A N P W B : Type}

/-- The only possible response type is the small type of primitive replies. -/
private theorem smallLayer {X : Type 1} [Small.{0} X] :
    Small.{0} (Part (ITree.Visible (Event A P W) B X)) := by
  let unpack : Unit ⊕ B ⊕ P × Store A W × (Reply A W → X) →
      Part (ITree.Visible (Event A P W) B X)
    | .inl _ => Part.none
    | .inr (.inl b) => Part.some (.ret b)
    | .inr (.inr (p, s, k)) => Part.some (.vis (.prim p s) k)
  apply small_of_surjective (f := unpack)
  intro t
  induction t using Part.induction_on with
  | hnone => exact ⟨.inl (), rfl⟩
  | hsome node =>
    cases node with
    | ret b => exact ⟨.inr (.inl b), rfl⟩
    | vis e k => cases e with
      | prim p s => exact ⟨.inr (.inr (p, s, k)), rfl⟩

theorem smallTree : Small.{0} (ITree.Tree (Event A P W) B) := by
  have : ∀ n, Small.{0} (ITree.Approx (Event A P W) B n) := by
    intro n
    induction n with
    | zero => change Small.{0} PUnit.{2}; infer_instance
    | succ n ih => exact @smallLayer A P W B _ ih
  exact small_of_injective (f := ITree.Tree.observe) fun _ _ h =>
    ITree.Tree.ext (congrFun h)

attribute [local instance] smallTree

variable {m : Type → Type v} [Monad m] [LawfulMonad m] [Iterate m] [LawfulElgotMonad m]
variable (rules : Rules A N P) (h : HandlerM m A P W)

private theorem fold_step (c : Config A N P W) :
    fold (eventHandler h) (stepM rules request c) = stepM rules h c := by
  unfold stepM
  cases dispatch rules c with
  | step r => exact ITree.Interpret.fold_ret _ r
  | request p rest =>
    rw [ITree.Interpret.fold_bind]
    rw [show fold (eventHandler h) (request p rest.store) = h p rest.store from
      ITree.Interpret.fold_trigger (E := Event A P W) (m := m) (eventHandler h) (.prim p rest.store)]
    exact bind_congr fun a => ITree.Interpret.fold_ret _ (resume rest a)

theorem fold_tree (c : Config A N P W) :
    fold (eventHandler h) (tree rules c) = denote rules h c := by
  rw [tree, denote, ITree.Interpret.fold_iter]
  simp only [fold_step, denote]

end Silmaril.Calculi.Forth.Denotation.Proofs
