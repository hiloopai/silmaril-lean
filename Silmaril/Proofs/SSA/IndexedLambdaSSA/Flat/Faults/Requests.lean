module

public import Silmaril.SSA.IndexedLambdaSSA.Flat.Faults.Defs

/-! # Execute a native fault prefix up to the unconsumed request -/

public section

namespace Silmaril.Proofs.SSA.IndexedLambdaSSA.Flat.Faults

open Silmaril.Isotope LambdaSSA.Resumption LambdaSSA.Semantics
open Silmaril.SSA.IndexedLambdaSSA.Flat.Faults

universe u v w
variable {Φ : Type u} {α : Type v} {σ : Type w}
  {instr : Φ → Value α → σ → Value α → σ → Prop}
  {faults : Φ → Value α → σ → σ → Prop} {env : Env α} {s t : σ}

private def Offers (instr : Φ → Value α → σ → Value α → σ → Prop)
    (faults : Φ → Value α → σ → σ → Prop) (c : Control α Φ) (s t : σ) : Prop :=
  ∃ f a m k, Run instr c s (.request f a k) m ∧ faults f a m t

private theorem before {c d : Control α Φ} {m : σ}
    (h : Run instr c s d m) (rest : Offers instr faults d m t) : Offers instr faults c s t := by
  obtain ⟨f, a, z, k, run, fail⟩ := rest
  exact ⟨f, a, z, k, h.trans run, fail⟩

private theorem term_offers {a : LambdaSSA.Tm Φ} (fail : Tm.Fault instr faults env a s t)
    (k : TermCont α Φ) : Offers instr faults (.term env a k) s t := by
  induction fail generalizing k with
  | op_arg _ ih => exact before (.single (.admin .op)) (ih _)
  | op_fault h call =>
    exact ⟨_, _, _, k, .head (.admin .op) ((term_eval_run h _).trans (.single (.admin .request))), call⟩
  | let₁_arg _ ih => exact before (.single (.admin .let₁)) (ih _)
  | pair_left _ ih => exact before (.single (.admin .pair)) (ih _)
  | let₂_arg _ ih => exact before (.single (.admin .let₂)) (ih _)
  | inl _ ih => exact before (.single (.admin .inl)) (ih _)
  | inr _ ih => exact before (.single (.admin .inr)) (ih _)
  | case_arg _ ih => exact before (.single (.admin .case)) (ih _)
  | abort_arg _ ih => exact before (.single (.admin .abort)) (ih _)
  | let₁_body h _ ih =>
    exact before (.head (.admin .let₁) ((term_eval_run h _).trans (.single (.admin .bind₁)))) (ih k)
  | pair_right h _ ih =>
    exact before (.head (.admin .pair) ((term_eval_run h _).trans (.single (.admin .pairLeft)))) (ih _)
  | let₂_body h _ ih =>
    exact before (.head (.admin .let₂) ((term_eval_run h _).trans (.single (.admin .bind₂)))) (ih k)
  | case_inl h _ ih =>
    exact before (.head (.admin .case) ((term_eval_run h _).trans (.single (.admin .caseLeft)))) (ih k)
  | case_inr h _ ih =>
    exact before (.head (.admin .case) ((term_eval_run h _).trans (.single (.admin .caseRight)))) (ih k)

private theorem region_offers {r : LambdaSSA.Region Φ} (fail : Region.Fault instr faults env r s t)
    (k : RegionCont α Φ) : Offers instr faults (.region env r k) s t := by
  induction fail using Region.Fault.rec
      (motive_2 := fun env n rows i a s t _ => ∀ k,
        Offers instr faults (.branch i a (.cfg env n rows k)) s t) generalizing k with
  | br h => exact before (.single (.admin .regionBr)) (term_offers h _)
  | let₁_arg h => exact before (.single (.admin .regionLet₁)) (term_offers h _)
  | let₂_arg h => exact before (.single (.admin .regionLet₂)) (term_offers h _)
  | case_arg h => exact before (.single (.admin .regionCase)) (term_offers h _)
  | let₁_body h _ ih =>
    exact before (.head (.admin .regionLet₁)
      ((term_eval_run h _).trans (.single (.admin .regionBind₁)))) (ih k)
  | let₂_body h _ ih =>
    exact before (.head (.admin .regionLet₂)
      ((term_eval_run h _).trans (.single (.admin .regionBind₂)))) (ih k)
  | case_inl h _ ih =>
    exact before (.head (.admin .regionCase)
      ((term_eval_run h _).trans (.single (.admin .regionLeft)))) (ih k)
  | case_inr h _ ih =>
    exact before (.head (.admin .regionCase)
      ((term_eval_run h _).trans (.single (.admin .regionRight)))) (ih k)
  | cfg_entry _ ih => exact before (.single (.admin .cfg)) (ih _)
  | cfg_follow h _ ih => exact before (.head (.admin .cfg) (region_eval_run h _)) (ih k)
  | body hi _ ih => exact before (.single (.admin (.follow hi))) (ih _)
  | step hi h _ ih => exact before (.head (.admin (.follow hi)) (region_eval_run h _)) (ih _)

theorem fault_requests {r : LambdaSSA.Region Φ} (fail : Region.Fault instr faults env r s t) :
    ∃ f a m, Requests instr env r s f a m ∧ faults f a m t := by
  obtain ⟨f, a, m, k, run, stop⟩ := region_offers fail .halt
  exact ⟨f, a, m, ⟨k, run⟩, stop⟩

end Silmaril.Proofs.SSA.IndexedLambdaSSA.Flat.Faults
