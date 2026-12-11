module

public import Silmaril.SSA.LambdaRTL.StatefulSSA.Loop.Defs
import Silmaril.Proofs.SSA.LambdaRTL.StatefulSSA.Correctness
import Silmaril.Semantics.Elgot.Thms

public section
namespace Silmaril.SSA.LambdaRTL.StatefulSSA.Proofs

open Silmaril.Isotope.LambdaSSA.Semantics (Env extend)
open Silmaril.Isotope.LambdaSSA.Semantics.Region (Eval Follow)
open CFG.Cyclic (Transfer toPartModel)

variable {V K F α : Type} (m : Model F Option α)

private theorem val_part (a : Val V) (σ : V → α) :
    a.eval (toPartModel m) σ = a.eval m σ := by
  induction a with
  | var | unit => rfl
  | pair _ _ il ir => exact congrArg₂ m.pair il ir

private theorem op_part (a : Op V F) (σ : V → α) :
    a.eval (toPartModel m) σ = Part.ofOption (a.eval m σ) := by
  cases a <;> simp only [Op.eval, val_part] <;> rfl

variable [DecidableEq K]

theorem ofAcyclic (exit : K → Nat) (r : Region V K F) :
    structured exit (Loop.Region.ofAcyclic r) = region exit r := by
  induction r generalizing exit <;>
    simp_all only [Loop.Region.ofAcyclic, structured, region]
  rfl

variable [DecidableEq V]

/-- The finite witness for Elgot iteration carries the register file from
each invocation of the handler to the next one. -/
private theorem iterate_follow (env : Env α) (exit : K → Nat) (k : K) (x : V)
    (body : Loop.Region V K F)
    (sim : ∀ env {σ out}, out ∈ body.evalRTL (toPartModel m) σ →
      Runs m env (structured (localExit exit k) body) σ (localExit exit k) out)
    {start : α × (V → α)} {out : Transfer V K α}
    (h : out ∈ Silmaril.Elgot.iter
      (fun p => Loop.routeRTL k <$> body.evalRTL (toPartModel m) (upd p.2 x p.1)) start) :
    Follow (step m) env (fun _ : Fin 1 => assign x (structured (localExit exit k) body))
      0 (.atom start.1) start.2 (exit out.1) (.atom out.2.1) out.2.2 := by
  have runs := (Silmaril.Elgot.Part.mem_iter_iff _ _ _).mp h
  clear h
  induction runs with
  | done h =>
      obtain ⟨e, he, route⟩ := (Part.mem_map_iff _).mp h
      refine .step (by decide) (.let₁ (.op .var rfl) (sim _ he)) ?_
      unfold Loop.routeRTL at route
      split at route
      · cases route
      · cases route
        simp only [localExit, ite_eq_right ‹_›]
        exact .exit (Nat.succ_le_succ (Nat.zero_le _))
  | more h _ ih =>
      obtain ⟨e, he, route⟩ := (Part.mem_map_iff _).mp h
      refine .step (by decide) (.let₁ (.op .var rfl) (sim _ he)) ?_
      unfold Loop.routeRTL at route
      split at route
      · cases route
        simpa only [localExit, ite_eq_left ‹e.1 = k›] using ih
      · cases route

theorem structured_mem (env : Env α) (exit : K → Nat) {r : Loop.Region V K F}
    {σ : V → α} {out : Transfer V K α} (h : out ∈ r.evalRTL (toPartModel m) σ) :
    Eval (step m) env (structured exit r) σ (exit out.1) (.atom out.2.1) out.2.2 := by
  induction r generalizing env exit out σ with
  | br =>
      obtain rfl := Part.mem_some_iff.mp h
      simp only [val_part]
      exact .br (evalValue m _ env σ)
  | let1 x o r ih =>
      obtain ⟨a, ha, hr⟩ := Part.mem_bind_iff.mp h
      rw [op_part, Part.mem_ofOption] at ha
      exact .let₁ (.op (evalOperand m env ha) rfl) (ih _ _ hr)
  | let2 x y o r ih =>
      obtain ⟨⟨a, b⟩, hab, hr⟩ := Part.mem_bind_iff.mp h
      obtain ⟨v, hv, hp⟩ := Part.mem_bind_iff.mp hab
      rw [op_part, Part.mem_ofOption] at hv
      have pair : m.unpair v = some (a, b) := Part.mem_ofOption.mp hp
      exact .let₂ (va := .atom a) (vb := .atom b) (s₁ := σ)
        (.op (evalOperand m env hv) (by simp [step, runInstr, pair]))
        (.let₁ (.op .var rfl) (.let₁ (.op .var rfl) (ih _ _ hr)))
  | case o x r y s il ir =>
      obtain ⟨d, hd, ht⟩ := Part.mem_bind_iff.mp h
      obtain ⟨v, hv, hs⟩ := Part.mem_bind_iff.mp hd
      rw [op_part, Part.mem_ofOption] at hv
      have tag : m.split v = some d := Part.mem_ofOption.mp hs
      cases d with
      | inl a =>
          exact .case_inl (va := .atom a) (s₁ := σ)
            (.op (evalOperand m env hv) (by simp [step, runInstr, tag]))
            (.let₁ (.op .var rfl) (il _ _ ht))
      | inr b =>
          exact .case_inr (va := .atom b) (s₁ := σ)
            (.op (evalOperand m env hv) (by simp [step, runInstr, tag]))
            (.let₁ (.op .var rfl) (ir _ _ ht))
  | join r k x t ir it =>
      obtain ⟨e, he, ht⟩ := Part.mem_bind_iff.mp h
      refine .cfg (ir env (localExit exit k) he) ?_
      by_cases hit : e.1 = k
      · simp only [localExit, hit, ↓reduceIte] at ht ⊢
        refine .step (by decide) (.let₁ (.op .var rfl) (it _ _ ht)) ?_
        exact .exit (Nat.succ_le_succ (Nat.zero_le _))
      · simp only [localExit, hit, ↓reduceIte] at ht ⊢
        obtain rfl := Part.mem_some_iff.mp ht
        exact .exit (Nat.succ_le_succ (Nat.zero_le _))
  | loop r k x t ir it =>
      obtain ⟨e, he, ht⟩ := Part.mem_bind_iff.mp h
      refine .cfg (ir env (localExit exit k) he) ?_
      by_cases hit : e.1 = k
      · simp only [localExit, hit, ↓reduceIte] at ht ⊢
        exact iterate_follow m env exit k x t (fun env => it env (localExit exit k)) ht
      · simp only [localExit, hit, ↓reduceIte] at ht ⊢
        obtain rfl := Part.mem_some_iff.mp ht
        exact .exit (Nat.succ_le_succ (Nat.zero_le _))

end Silmaril.SSA.LambdaRTL.StatefulSSA.Proofs
