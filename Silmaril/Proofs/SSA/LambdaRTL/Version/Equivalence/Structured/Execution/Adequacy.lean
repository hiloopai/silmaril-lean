module

public import Silmaril.SSA.LambdaRTL.Version.Equivalence.Structured.Execution.Defs

public section

namespace Silmaril.Proofs.SSA.LambdaRTL.Version.Equivalence.Structured

open Silmaril.Elgot Silmaril.SSA.LambdaRTL Silmaril.SSA.LambdaRTL.Version.Equivalence.Structured

universe v w
variable {V L : Type w} {F : Type v} {M : Type w → Type w} {α : Type w}
variable [DecidableEq V] [DecidableEq L] [Monad M] [LawfulMonad M] [Iterate M] [LawfulElgotMonad M]

theorem exec_eq_bind (m : Model F M α) (r : Loop.Region V L F) {B : Type w}
    (k : Transfer V L α → M B) (σ : V → α) : exec m r k σ = r.evalRTL m σ >>= k := by
  induction r generalizing B σ with
  | br => simp only [exec, Loop.Region.evalRTL, pure_bind]
  | let1 _ _ _ ih | let2 _ _ _ _ ih => simp only [exec, Loop.Region.evalRTL, bind_assoc, ih]
  | case _ _ _ _ _ ir is =>
    simp only [exec, Loop.Region.evalRTL, bind_assoc]
    exact bind_congr fun _ => bind_congr fun s => by cases s <;> simp only [ir, is]
  | join _ _ _ _ ir it =>
    simp only [exec, Loop.Region.evalRTL, ir, bind_assoc]
    exact bind_congr fun _ => by split <;> simp only [it, pure_bind]
  | loop r ℓ x t ir it =>
    let step := fun p : α × (V → α) => Loop.routeRTL ℓ <$> t.evalRTL m (upd p.2 x p.1)
    have body : (fun p : α × (V → α) => exec m t
        (fun e => if e.1 = ℓ then pure (.inr e.2) else Sum.inl <$> k e) (upd p.2 x p.1)) =
        mapReturn step k := by
      funext p
      simp only [it, mapReturn, step, ← bind_pure_comp, bind_assoc, pure_bind]
      exact bind_congr fun e => by by_cases h : e.1 = ℓ <;> simp [Loop.routeRTL, h, Function.comp_def]
    simp only [exec, Loop.Region.evalRTL, body, ir, bind_assoc]
    refine bind_congr fun e => ?_
    split
    · exact (congrFun (LawfulElgotMonad.naturality step k) e.2).symm
    · exact (pure_bind _ _).symm

end Silmaril.Proofs.SSA.LambdaRTL.Version.Equivalence.Structured
