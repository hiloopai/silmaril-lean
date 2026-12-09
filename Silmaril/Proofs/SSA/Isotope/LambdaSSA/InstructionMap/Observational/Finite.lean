module

public import Silmaril.SSA.Isotope.Institution.Observational.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.InstructionMap.Thms

public section

namespace Silmaril.Isotope.LambdaSSA.Semantics.InstructionMap.Observational

universe u v a s

variable {Φ : Type u} {Ψ : Type v} {α : Type a} {σ : Type s}
  (f : Φ → Ψ) (instr : Ψ → Value α → σ → Value α → σ → Prop)
  (faults : Ψ → Value α → σ → σ → Prop) (prim : Ψ → Value α → σ → Prop)

private theorem tmEval {env : Env α} {e : LambdaSSA.Tm Φ} {s t : σ} {a : Value α} :
    Tm.Eval instr env (e.mapInstr f) s a t ↔ Tm.Eval (instr ∘ f) env e s a t :=
  Tm.Eval.mapInstr_iff f (fun _ _ _ _ _ => Iff.rfl)

private theorem regionEval {env : Env α} {r : LambdaSSA.Region Φ} {s t : σ} {i : Nat} {a : Value α} :
    Region.Eval instr env (r.mapInstr f) s i a t ↔ Region.Eval (instr ∘ f) env r s i a t :=
  Region.Eval.mapInstr_iff f (fun _ _ _ _ _ => Iff.rfl)

private theorem tmFaultForward {env : Env α} {e : LambdaSSA.Tm Φ} {s t : σ}
    (run : Tm.Fault (instr ∘ f) (faults ∘ f) env e s t) :
    Tm.Fault instr faults env (e.mapInstr f) s t := by
  induction run with
  | op_arg _ ih => exact .op_arg ih
  | op_fault eval fault => exact .op_fault ((tmEval f instr).mpr eval) fault
  | let₁_arg _ ih => exact .let₁_arg ih
  | let₁_body eval _ ih => exact .let₁_body ((tmEval f instr).mpr eval) ih
  | pair_left _ ih => exact .pair_left ih
  | pair_right eval _ ih => exact .pair_right ((tmEval f instr).mpr eval) ih
  | let₂_arg _ ih => exact .let₂_arg ih
  | let₂_body eval _ ih => exact .let₂_body ((tmEval f instr).mpr eval) ih
  | inl _ ih => exact .inl ih
  | inr _ ih => exact .inr ih
  | case_arg _ ih => exact .case_arg ih
  | case_inl eval _ ih => exact .case_inl ((tmEval f instr).mpr eval) ih
  | case_inr eval _ ih => exact .case_inr ((tmEval f instr).mpr eval) ih
  | abort_arg _ ih => exact .abort_arg ih

private theorem tmFaultBackward {env : Env α} {e : LambdaSSA.Tm Ψ} {s t : σ}
    (run : Tm.Fault instr faults env e s t) :
    ∀ source : LambdaSSA.Tm Φ, e = source.mapInstr f → Tm.Fault (instr ∘ f) (faults ∘ f) env source s t := by
  induction run <;> intro source eq <;> cases source <;> cases eq
  case op_arg => exact .op_arg (by apply_assumption; rfl)
  case op_fault fault eval => exact .op_fault ((tmEval f instr).mp eval) fault
  case let₁_arg => exact .let₁_arg (by apply_assumption; rfl)
  case let₁_body eval _ ih => exact .let₁_body ((tmEval f instr).mp eval) (ih _ rfl)
  case pair_left => exact .pair_left (by apply_assumption; rfl)
  case pair_right eval _ ih => exact .pair_right ((tmEval f instr).mp eval) (ih _ rfl)
  case let₂_arg => exact .let₂_arg (by apply_assumption; rfl)
  case let₂_body eval _ ih => exact .let₂_body ((tmEval f instr).mp eval) (ih _ rfl)
  case inl => exact .inl (by apply_assumption; rfl)
  case inr => exact .inr (by apply_assumption; rfl)
  case case_arg => exact .case_arg (by apply_assumption; rfl)
  case case_inl eval _ ih => exact .case_inl ((tmEval f instr).mp eval) (ih _ rfl)
  case case_inr eval _ ih => exact .case_inr ((tmEval f instr).mp eval) (ih _ rfl)
  case abort_arg => exact .abort_arg (by apply_assumption; rfl)

private theorem regionFaultForward {env : Env α} {r : LambdaSSA.Region Φ} {s t : σ}
    (run : Region.Fault (instr ∘ f) (faults ∘ f) env r s t) :
    Region.Fault instr faults env (r.mapInstr f) s t := by
  induction run using Region.Fault.rec
      (motive_2 := fun env _ blocks label arg s t _ =>
        Region.FollowFault instr faults env (fun i => (blocks i).mapInstr f) label arg s t) with
  | br arg => exact .br (tmFaultForward f instr faults arg)
  | let₁_arg arg => exact .let₁_arg (tmFaultForward f instr faults arg)
  | let₁_body eval _ ih => exact .let₁_body ((tmEval f instr).mpr eval) ih
  | let₂_arg arg => exact .let₂_arg (tmFaultForward f instr faults arg)
  | let₂_body eval _ ih => exact .let₂_body ((tmEval f instr).mpr eval) ih
  | case_arg arg => exact .case_arg (tmFaultForward f instr faults arg)
  | case_inl eval _ ih => exact .case_inl ((tmEval f instr).mpr eval) ih
  | case_inr eval _ ih => exact .case_inr ((tmEval f instr).mpr eval) ih
  | cfg_entry _ ih => exact .cfg_entry ih
  | cfg_follow eval _ ih => exact .cfg_follow ((regionEval f instr).mpr eval) ih
  | body inside _ ih => exact .body inside ih
  | step inside eval _ ih => exact .step inside ((regionEval f instr).mpr eval) ih

private theorem regionFaultBackward {env : Env α} {r : LambdaSSA.Region Ψ} {s t : σ}
    (run : Region.Fault instr faults env r s t) :
    ∀ source : LambdaSSA.Region Φ, r = source.mapInstr f →
      Region.Fault (instr ∘ f) (faults ∘ f) env source s t := by
  induction run using Region.Fault.rec
      (motive_2 := fun env n blocks label arg s t _ =>
        ∀ source : Fin n → LambdaSSA.Region Φ, (∀ i, blocks i = (source i).mapInstr f) →
          Region.FollowFault (instr ∘ f) (faults ∘ f) env source label arg s t) with
  | br arg => intro source eq; cases source <;> cases eq; exact .br (tmFaultBackward f instr faults arg _ rfl)
  | let₁_arg arg => intro source eq; cases source <;> cases eq; exact .let₁_arg (tmFaultBackward f instr faults arg _ rfl)
  | let₁_body eval _ ih => intro source eq; cases source <;> cases eq; exact .let₁_body ((tmEval f instr).mp eval) (ih _ rfl)
  | let₂_arg arg => intro source eq; cases source <;> cases eq; exact .let₂_arg (tmFaultBackward f instr faults arg _ rfl)
  | let₂_body eval _ ih => intro source eq; cases source <;> cases eq; exact .let₂_body ((tmEval f instr).mp eval) (ih _ rfl)
  | case_arg arg => intro source eq; cases source <;> cases eq; exact .case_arg (tmFaultBackward f instr faults arg _ rfl)
  | case_inl eval _ ih => intro source eq; cases source <;> cases eq; exact .case_inl ((tmEval f instr).mp eval) (ih _ rfl)
  | case_inr eval _ ih => intro source eq; cases source <;> cases eq; exact .case_inr ((tmEval f instr).mp eval) (ih _ rfl)
  | cfg_entry _ ih => intro source eq; cases source <;> cases eq; exact .cfg_entry (ih _ rfl)
  | cfg_follow eval _ ih =>
    intro source eq; cases source <;> cases eq
    exact .cfg_follow ((regionEval f instr).mp eval) (ih _ (fun _ => rfl))
  | body inside _ ih source eq => exact .body inside (ih _ (eq _))
  | step inside eval _ ih source eq =>
    rw [eq] at eval
    exact .step inside ((regionEval f instr).mp eval) (ih source eq)

theorem fault_iff {env : Env α} {r : LambdaSSA.Region Φ} {s t : σ} :
    Region.Fault instr faults env (r.mapInstr f) s t ↔
      Region.Fault (instr ∘ f) (faults ∘ f) env r s t :=
  ⟨fun run => regionFaultBackward f instr faults run r rfl, regionFaultForward f instr faults⟩

theorem tmDivergesForward {env : Env α} {e : LambdaSSA.Tm Φ} {s : σ}
    (run : Tm.ExternalDiverges (instr ∘ f) (prim ∘ f) env e s) :
    Tm.ExternalDiverges instr prim env (e.mapInstr f) s := by
  induction run with
  | op_arg _ ih => exact .op_arg ih
  | primitive eval div => exact .primitive ((tmEval f instr).mpr eval) div
  | let₁_arg _ ih => exact .let₁_arg ih
  | let₁_body eval _ ih => exact .let₁_body ((tmEval f instr).mpr eval) ih
  | pair_left _ ih => exact .pair_left ih
  | pair_right eval _ ih => exact .pair_right ((tmEval f instr).mpr eval) ih
  | let₂_arg _ ih => exact .let₂_arg ih
  | let₂_body eval _ ih => exact .let₂_body ((tmEval f instr).mpr eval) ih
  | inl _ ih => exact .inl ih
  | inr _ ih => exact .inr ih
  | case_arg _ ih => exact .case_arg ih
  | case_inl eval _ ih => exact .case_inl ((tmEval f instr).mpr eval) ih
  | case_inr eval _ ih => exact .case_inr ((tmEval f instr).mpr eval) ih
  | abort_arg _ ih => exact .abort_arg ih

theorem tmDivergesBackward {env : Env α} {e : LambdaSSA.Tm Ψ} {s : σ}
    (run : Tm.ExternalDiverges instr prim env e s) :
    ∀ source : LambdaSSA.Tm Φ, e = source.mapInstr f → Tm.ExternalDiverges (instr ∘ f) (prim ∘ f) env source s := by
  induction run <;> intro source eq <;> cases source <;> cases eq
  case op_arg => exact .op_arg (by apply_assumption; rfl)
  case primitive div eval => exact .primitive ((tmEval f instr).mp eval) div
  case let₁_arg => exact .let₁_arg (by apply_assumption; rfl)
  case let₁_body eval _ ih => exact .let₁_body ((tmEval f instr).mp eval) (ih _ rfl)
  case pair_left => exact .pair_left (by apply_assumption; rfl)
  case pair_right eval _ ih => exact .pair_right ((tmEval f instr).mp eval) (ih _ rfl)
  case let₂_arg => exact .let₂_arg (by apply_assumption; rfl)
  case let₂_body eval _ ih => exact .let₂_body ((tmEval f instr).mp eval) (ih _ rfl)
  case inl => exact .inl (by apply_assumption; rfl)
  case inr => exact .inr (by apply_assumption; rfl)
  case case_arg => exact .case_arg (by apply_assumption; rfl)
  case case_inl eval _ ih => exact .case_inl ((tmEval f instr).mp eval) (ih _ rfl)
  case case_inr eval _ ih => exact .case_inr ((tmEval f instr).mp eval) (ih _ rfl)
  case abort_arg => exact .abort_arg (by apply_assumption; rfl)

end Silmaril.Isotope.LambdaSSA.Semantics.InstructionMap.Observational
