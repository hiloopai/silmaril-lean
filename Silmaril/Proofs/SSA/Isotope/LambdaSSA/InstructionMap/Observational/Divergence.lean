module

public import Silmaril.SSA.Isotope.LambdaSSA.InstructionMap.Thms
public import Silmaril.SSA.Isotope.Institution.Observational.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.InstructionMap.Observational.Finite

public section

namespace Silmaril.Isotope.LambdaSSA.Semantics.InstructionMap.Observational

universe u v a s

variable {Φ : Type u} {Ψ : Type v} {α : Type a} {σ : Type s}
  (f : Φ → Ψ) (instr : Ψ → Value α → σ → Value α → σ → Prop)
  (prim : Ψ → Value α → σ → Prop)

private def mapConfig : Config α Φ σ → Config α Ψ σ
  | .region env r s => .region env (r.mapInstr f) s
  | .follow env blocks i a s => .follow env (fun j => (blocks j).mapInstr f) i a s

private theorem stepForward {P : Config α Φ σ → Prop} {Q : Config α Ψ σ → Prop}
    (next : ∀ c, P c → Q (mapConfig f c)) {c : Config α Φ σ}
    (step : External.DivergenceStep (instr ∘ f) (prim ∘ f) P c) :
    External.DivergenceStep instr prim Q (mapConfig f c) := by
  cases step with
  | br h => exact .br (tmDivergesForward f instr prim h)
  | let₁_arg h => exact .let₁_arg (tmDivergesForward f instr prim h)
  | let₂_arg h => exact .let₂_arg (tmDivergesForward f instr prim h)
  | case_arg h => exact .case_arg (tmDivergesForward f instr prim h)
  | core step =>
    apply External.DivergenceStep.core
    cases step with
    | let₁ run rest => exact .let₁ (run.mapInstr f (fun _ _ _ _ _ h => h)) (next _ rest)
    | let₂ run rest => exact .let₂ (run.mapInstr f (fun _ _ _ _ _ h => h)) (next _ rest)
    | case_inl run rest => exact .case_inl (run.mapInstr f (fun _ _ _ _ _ h => h)) (next _ rest)
    | case_inr run rest => exact .case_inr (run.mapInstr f (fun _ _ _ _ _ h => h)) (next _ rest)
    | cfg_entry rest => exact .cfg_entry (next _ rest)
    | cfg_follow run rest => exact .cfg_follow (run.mapInstr f (fun _ _ _ _ _ h => h)) (next _ rest)
    | follow_body inside rest => exact .follow_body inside (next _ rest)
    | follow_next inside run rest => exact .follow_next inside (run.mapInstr f (fun _ _ _ _ _ h => h)) (next _ rest)

private theorem stepBackward {Q : Config α Ψ σ → Prop} {c' : Config α Ψ σ}
    (step : External.DivergenceStep instr prim Q c') :
    ∀ c, c' = mapConfig f c →
      External.DivergenceStep (instr ∘ f) (prim ∘ f) (Q ∘ mapConfig f) c := by
  cases step with
  | br h =>
    intro c eq
    cases c with
    | follow => cases eq
    | region env r s =>
      cases r <;> cases eq
      exact .br (tmDivergesBackward f instr prim h _ rfl)
  | let₁_arg h =>
    intro c eq
    cases c with
    | follow => cases eq
    | region env r s =>
      cases r <;> cases eq
      exact .let₁_arg (tmDivergesBackward f instr prim h _ rfl)
  | let₂_arg h =>
    intro c eq
    cases c with
    | follow => cases eq
    | region env r s =>
      cases r <;> cases eq
      exact .let₂_arg (tmDivergesBackward f instr prim h _ rfl)
  | case_arg h =>
    intro c eq
    cases c with
    | follow => cases eq
    | region env r s =>
      cases r <;> cases eq
      exact .case_arg (tmDivergesBackward f instr prim h _ rfl)
  | core step =>
    intro c eq
    apply External.DivergenceStep.core
    cases step with
    | let₁ run rest | let₂ run rest | case_inl run rest | case_inr run rest =>
      cases c with
      | follow => cases eq
      | region env r s =>
        cases r <;> cases eq
        first
          | exact .let₁ ((Tm.Eval.mapInstr_iff f (fun _ _ _ _ _ => Iff.rfl)).mp run) rest
          | exact .let₂ ((Tm.Eval.mapInstr_iff f (fun _ _ _ _ _ => Iff.rfl)).mp run) rest
          | exact .case_inl ((Tm.Eval.mapInstr_iff f (fun _ _ _ _ _ => Iff.rfl)).mp run) rest
          | exact .case_inr ((Tm.Eval.mapInstr_iff f (fun _ _ _ _ _ => Iff.rfl)).mp run) rest
    | cfg_entry rest =>
      cases c with
      | follow => cases eq
      | region env r s =>
        cases r <;> cases eq
        exact .cfg_entry rest
    | cfg_follow run rest =>
      cases c with
      | follow => cases eq
      | region env r s =>
        cases r <;> cases eq
        exact .cfg_follow ((Region.Eval.mapInstr_iff f (fun _ _ _ _ _ => Iff.rfl)).mp run) rest
    | follow_body inside rest =>
      cases c <;> cases eq
      exact .follow_body inside rest
    | follow_next inside run rest =>
      cases c <;> cases eq
      exact .follow_next inside ((Region.Eval.mapInstr_iff f (fun _ _ _ _ _ => Iff.rfl)).mp run) rest

theorem divergence_iff (env : Env α) (r : LambdaSSA.Region Φ) (s : σ) :
    External.Diverges instr prim (.region env (r.mapInstr f) s) ↔
      External.Diverges (instr ∘ f) (prim ∘ f) (.region env r s) := by
  constructor
  · intro run
    apply External.Diverges.coinduct (External.Diverges instr prim ∘ mapConfig f) _ (c := .region env r s) run
    intro c h
    exact stepBackward f instr prim h.unfold c rfl
  · intro run
    let Q : Config α Ψ σ → Prop := fun c =>
      ∃ b, c = mapConfig f b ∧ External.Diverges (instr ∘ f) (prim ∘ f) b
    apply External.Diverges.coinduct Q _ (c := .region env (r.mapInstr f) s) ⟨.region env r s, rfl, run⟩
    rintro _ ⟨b, rfl, h⟩
    exact stepForward f instr prim (fun c h => ⟨c, rfl, h⟩) h.unfold

end Silmaril.Isotope.LambdaSSA.Semantics.InstructionMap.Observational
