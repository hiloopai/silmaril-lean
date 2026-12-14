module

public import Silmaril.Calculi.Forth.Control.Denotation.Loop.Thms
public import Silmaril.Proofs.Calculi.Forth.Control.Denotation.Agreement.Terms

/-! # Compiled regions, including recursive block tables -/

public section
namespace Silmaril.Calculi.Forth.Control.Denotation.Proofs

open Elgot Isotope Isotope.LambdaSSA.Semantics
open Interaction (Transfer BlockInput)
open Forth.Denotation (code code_append after)

universe v
variable {α Φ W : Type} {m : Type → Type v}
variable [Monad m] [LawfulMonad m] [Iterate m] [LawfulElgotMonad m]
variable (input : Env α) (instr : Erasure.Primitive (StateT W m) Φ α)

theorem regionFramed (r : LambdaSSA.Region Φ) :
    Framed input instr (region r) (fun p : Transfer α => .jump p.1 p.2)
      (fun env => Erasure.region bad bad instr env r) := by
  induction r <;> intro vs xs w
  case br k a =>
    rw [region, code_append, termFramed input instr a]
    simp only [Erasure.region, StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind, after,
      stack, Stack.apply]
  case let₁ a r h =>
    rw [region, code_append, termFramed input instr a]
    simp only [Erasure.region, StateT.run_bind, bind_assoc, pure_bind, after, bindOne h]
  case let₂ a r h =>
    rw [region, code_append, termFramed input instr a]
    simp only [Erasure.region, StateT.run_bind, bind_assoc, pure_bind, after, bindPair h]
    rfl
  case case a l r hl hr =>
    rw [region, code_append, termFramed input instr a]
    simp only [Erasure.region, StateT.run_bind, bind_assoc, pure_bind, after, split hl hr]
    rfl
  case cfg e n bs he hb =>
    let router := route (α := α) (fun i => region (bs i))
    let body := fun i : BlockInput α n =>
      Erasure.region bad bad instr (extend (context input vs) i.2) (bs i.1)
    have routed (i : BlockInput α n) (t : W) :
        code rules (minimal input instr) router ⟨.jump i.1.val i.2 :: .frame vs :: xs, t⟩ =
          ((body i).run t >>= pure ∘ tagged (.frame vs :: xs)) := by
      rw [show router = route _ from rfl, routeScope]
      exact bindOne (hb i.1) i.2 vs xs t
    rw [region, code_append, he]
    simp only [Erasure.region, StateT.run_bind, bind_assoc, pure_bind, after]
    congr 1
    funext out
    exact code_loop input instr router (.frame vs :: xs) body routed out.1 out.2

end Silmaril.Calculi.Forth.Control.Denotation.Proofs
