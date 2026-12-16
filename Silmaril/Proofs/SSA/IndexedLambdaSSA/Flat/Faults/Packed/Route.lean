module

public import Silmaril.SSA.IndexedLambdaSSA.Flat.Faults.Packed.Defs

/-! # Routing a completed jump and propagating a fault before routing -/

public section

namespace Silmaril.Proofs.SSA.IndexedLambdaSSA.Flat.Faults.Packed

open Silmaril.Isotope LambdaSSA LambdaSSA.Region LambdaSSA.FiniteCFG
open LambdaSSA.Semantics (Env extend)
open SyntacticCategory (iterationBody iterationDispatch)

universe u v w
variable {Φ : Type u} {α : Type v} {σ : Type w} {b l n j : Nat}
  {instr : Φ → Value α → σ → Value α → σ → Prop}
  {faults : Φ → Value α → σ → σ → Prop} {env : Env α} {s t : σ} {a z : Value α}

private abbrev routing (b : Nat) : Nat → Region Φ :=
  compLSubst (routeExit b) (fun _ => iterationDispatch)

private theorem routing_lift : liftLSubstVars (routing (Φ := Φ) b) = routing b := by
  rw [routing, ← compLSubst_liftVars, liftLSubstVars_routeExit]
  rfl

private theorem tag_eval (i : Nat) :
    Semantics.Tm.Eval instr env (packedExitArg i (.var 0)) s z t →
      z = packedExitValue i (env 0) ∧ t = s := by
  induction i generalizing z with
  | zero => intro h; cases h with | inl h => cases h; exact ⟨rfl, rfl⟩
  | succ i ih =>
    intro h
    cases h with | inr h => obtain ⟨rfl, rfl⟩ := ih h; exact ⟨rfl, rfl⟩

private theorem tag_safe (i : Nat) :
    ¬ Semantics.Tm.Fault instr faults env (packedExitArg i (.var 0)) s t := by
  induction i with
  | zero => intro h; cases h with | inl h => cases h
  | succ i ih => intro h; cases h with | inr h => exact ih h

private theorem routing_eval (i : Nat) :
    Semantics.Region.Eval instr (extend env a) (routing b i) s j z t ↔
      (if i < b then j = 0 ∧ z = packedExitValue i a
       else j = 1 ∧ z = packedExitValue (i - b) a) ∧ t = s := by
  unfold routing compLSubst routeExit
  split
  · constructor
    · intro run
      cases run with
      | case_inl arg _ => cases arg
      | case_inr arg body =>
        cases arg with | inr tag =>
          obtain ⟨rfl, rfl⟩ := tag_eval i tag
          cases body with | br ret => cases ret; exact ⟨⟨rfl, rfl⟩, rfl⟩
    · rintro ⟨⟨rfl, rfl⟩, rfl⟩
      exact .case_inr (.inr (packedExitArg_eval .var i)) (.br .var)
  · constructor
    · intro run
      cases run with
      | case_inr arg _ => cases arg
      | case_inl arg body =>
        cases arg with | inl tag =>
          obtain ⟨rfl, rfl⟩ := tag_eval (i - b) tag
          cases body with | br ret => cases ret; exact ⟨⟨rfl, rfl⟩, rfl⟩
    · rintro ⟨⟨rfl, rfl⟩, rfl⟩
      exact .case_inl (.inl (packedExitArg_eval .var (i - b))) (.br .var)

private theorem routing_safe (i : Nat) :
    ¬ Semantics.Region.Fault instr faults env (routing b i) s t := by
  unfold routing compLSubst routeExit
  split <;> intro h <;> cases h with
  | case_arg arg => cases arg; exact tag_safe _ (by assumption)
  | case_inl _ ret | case_inr _ ret => cases ret with | br arg => cases arg

theorem body_eval (r : LambdaSSA.Flat Φ l n) :
    Semantics.Region.Eval instr env (iterationBody (routedFlat b r)) s j z t ↔
      ∃ i a, Semantics.Region.Eval instr env r.erase s i a t ∧
        (if i < b then j = 0 ∧ z = packedExitValue i a
         else j = 1 ∧ z = packedExitValue (i - b) a) := by
  rw [iterationBody, routedFlat, lsubst_comp, flat_bindBranchArguments_lsubst_eval_iff]
  constructor
  · rintro ⟨i, a, _, head, next⟩
    obtain ⟨tag, rfl⟩ := (routing_eval i).mp next
    exact ⟨i, a, head, tag⟩
  · rintro ⟨i, a, head, tag⟩
    exact ⟨i, a, t, head, (routing_eval i).mpr ⟨tag, rfl⟩⟩

theorem body_fault (r : LambdaSSA.Flat Φ l n) :
    Semantics.Region.Fault instr faults env (iterationBody (routedFlat b r)) s t ↔
      Semantics.Region.Fault instr faults env r.erase s t := by
  rw [iterationBody, routedFlat, lsubst_comp]
  change Semantics.Region.Fault instr faults env (r.erase.bindBranchArguments.lsubst (routing b)) s t ↔ _
  induction r generalizing env s with
  | br i a =>
    change Semantics.Region.Fault instr faults env
      (.let₁ _ (compLSubst labelId (routing b) i.val)) s t ↔ _
    rw [compLSubst_id_left]
    constructor
    · intro h
      cases h with
      | let₁_arg h => exact .br h
      | let₁_body _ h => exact (routing_safe _ h).elim
    · intro h; cases h with | br h => exact .let₁_arg h
  | let₁ _ _ ih =>
    simp only [LambdaSSA.Flat.erase, bindBranchArguments, lsubst, routing_lift]
    constructor
    · intro h; cases h with
      | let₁_arg h => exact .let₁_arg h
      | let₁_body arg h => exact .let₁_body arg (ih.mp h)
    · intro h; cases h with
      | let₁_arg h => exact .let₁_arg h
      | let₁_body arg h => exact .let₁_body arg (ih.mpr h)
  | let₂ _ _ ih =>
    simp only [LambdaSSA.Flat.erase, bindBranchArguments, lsubst, routing_lift]
    constructor
    · intro h; cases h with
      | let₂_arg h => exact .let₂_arg h
      | let₂_body arg h => exact .let₂_body arg (ih.mp h)
    · intro h; cases h with
      | let₂_arg h => exact .let₂_arg h
      | let₂_body arg h => exact .let₂_body arg (ih.mpr h)
  | case _ _ _ il ir =>
    simp only [LambdaSSA.Flat.erase, bindBranchArguments, lsubst, routing_lift]
    constructor
    · intro h; cases h with
      | case_arg h => exact .case_arg h
      | case_inl arg h => exact .case_inl arg (il.mp h)
      | case_inr arg h => exact .case_inr arg (ir.mp h)
    · intro h; cases h with
      | case_arg h => exact .case_arg h
      | case_inl arg h => exact .case_inl arg (il.mpr h)
      | case_inr arg h => exact .case_inr arg (ir.mpr h)

end Silmaril.Proofs.SSA.IndexedLambdaSSA.Flat.Faults.Packed
