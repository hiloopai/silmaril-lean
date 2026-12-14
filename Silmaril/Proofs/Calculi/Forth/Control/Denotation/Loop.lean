module

public import Silmaril.Proofs.Calculi.Forth.Control.Denotation.Loop.Round

/-! # Relating the Forth loop to stateful Isotope block iteration -/

public section
namespace Silmaril.Calculi.Forth.Control.Denotation.Proofs

open Elgot Isotope.LambdaSSA.Semantics
open Interaction (Transfer BlockInput splitTransfer)
open Loop (round iter_round next)

universe v
variable {α Φ W : Type} {n : Nat} {m : Type → Type v}
variable [Monad m] [LawfulMonad m] [Iterate m] [LawfulElgotMonad m]
variable (input : Env α) (instr : Erasure.Primitive (StateT W m) Φ α)
variable (router : Program α Φ) (xs : List (Cell α))

private def inside (y : BlockInput α n × W) : Store α W :=
  ⟨.jump y.1.1.val y.1.2 :: xs, y.2⟩

private def outside (n : Nat) (y : Transfer α × W) : Store α W :=
  ⟨.jump (y.1.1 + n) y.1.2 :: xs, y.2⟩

/-- A nonlocal jump finishes in one last test. -/
private theorem leave (y : Transfer α × W) :
    iter (round n router (minimal input instr)) (outside xs n y) = pure (tagged xs y) := by
  rw [congrFun (LawfulElgotMonad.fixpoint _) (outside xs n y)]
  have h : ¬ y.1.1 + n < n := by omega
  simp [round, minimal, outside, Stack.apply, h, rules, tagged]

variable (body : BlockInput α n → StateT W m (Transfer α))
variable (route_eq : ∀ (i : BlockInput α n) w,
  Forth.Denotation.code rules (minimal input instr) router ⟨.jump i.1.val i.2 :: xs, w⟩ =
    ((body i).run w >>= pure ∘ tagged xs))

private def blockStep (i : BlockInput α n) := body i >>= fun p => pure (splitTransfer n p)

include route_eq

omit [LawfulElgotMonad m] in
/-- A source exit has already subtracted the arity. Redirect it to a
nonlocal Forth jump, restoring the index expected by the last test. -/
private theorem dispatch_square (y : BlockInput α n × W) :
    round n router (minimal input instr) (inside xs y) =
      (Elgot.StateT.body (blockStep body) y >>= pure ∘
        Sum.elim (Sum.inr ∘ outside xs n) (Sum.inr ∘ inside xs)) := by
  rcases y with ⟨i, w⟩
  simp only [round, inside, minimal, Stack.apply, i.1.isLt, ↓reduceIte, pure_bind,
    show (rules (α := α) (Φ := Φ)).test (.flag true) = true from rfl]
  rw [route_eq i w]
  simp only [Elgot.StateT.body, blockStep, StateT.run_bind, StateT.run_pure, bind_assoc,
    Function.comp_apply, pure_bind]
  apply bind_congr
  rintro ⟨⟨k, x⟩, t⟩
  by_cases hk : k < n <;> simp [tagged, next, splitTransfer, hk, Elgot.StateT.distribute, inside, outside]
  rw [Nat.sub_add_cancel (Nat.le_of_not_gt hk)]

private theorem iterate_local (i : BlockInput α n) (w : W) :
    iter (round n router (minimal input instr)) (inside xs (i, w)) =
      ((iter (blockStep body) i).run w >>= pure ∘ tagged xs) := by
  rw [iter_transfer _ _ _ _ (dispatch_square input instr router xs body route_eq)]
  apply bind_congr
  intro y
  exact leave input instr router xs y

theorem code_loop (p : Transfer α) (w : W) :
    Forth.Denotation.code rules (minimal input instr) [.call (.loop n router)]
      ⟨.jump p.1 p.2 :: xs, w⟩ = ((dispatchBlocks body p).run w >>= pure ∘ tagged xs) := by
  rw [iter_round]
  by_cases hp : p.1 < n
  · simp only [dispatchBlocks, splitTransfer, hp, ↓reduceDIte, Sum.elim_inr]
    exact iterate_local input instr router xs body route_eq (⟨p.1, hp⟩, p.2) w
  · simp only [dispatchBlocks, splitTransfer, hp, ↓reduceDIte, Sum.elim_inl, StateT.run_pure, pure_bind,
      Function.comp_apply]
    simpa [outside, Nat.sub_add_cancel (Nat.le_of_not_gt hp)] using
      (leave (n := n) input instr router xs ((p.1 - n, p.2), w))

end Silmaril.Calculi.Forth.Control.Denotation.Proofs
