module

public import Silmaril.Logic.Lem.Recursion.Partial.Defs

public section

namespace Silmaril.Logic.Lem.Recursion.Proofs

open Core Semantics.Domain OmegaCompletePartialOrder
open Parameterized (results)

variable {I : TypeModel} {n k d : Nat} {F : Fragment} {S : Signature n k} {δ : TyEnv n}
  {Γ : Ctx n d} {b : Ty n} (g : Group F S) (M : Model F)

private theorem run_option (f : Table S δ Option) (t : Body F S Γ b) (ρ : Env δ Γ) :
    t.run M (fun x => Part.ofOption (f x)) ρ = Part.ofOption (t.run M f ρ) := by
  induction t with
  | ret t => rfl
  | branch p yes no hy hn => simp only [Body.run]; split <;> apply_assumption
  | call i arg next ih =>
    simp only [Body.run, Part.bind_eq_bind, ih]
    cases f ⟨i, arg.eval M δ ρ⟩ <;> simp [Part.ofOption]

private theorem stage (depth : Nat) :
    kleeneChain (g.bodyMap M δ).toMono depth = fun x => Part.ofOption (g.eval M δ depth x) := by
  induction depth with
  | zero => rfl
  | succ depth ih =>
    rw [kleeneChain_succ, ih]
    exact funext fun x => run_option M _ (g.frame x).body (g.frame x).env

theorem results_denote :
    results (g.denote M δ) = ⨆ depth, results (fun x => Part.ofOption (g.eval M δ depth x)) := by
  simp only [← stage]
  unfold Group.denote fix
  rw [results.ωScottContinuous.map_ωSup]
  exact le_antisymm (ωSup_le _ _ fun i => le_iSup _ i) (iSup_le fun i =>
    le_ωSup ((kleeneChain (g.bodyMap M δ).toMono).map results.toMono) i)

private theorem run_some (f : Table S δ Id) (t : Body F S Γ b) (ρ : Env δ Γ) :
    t.run M (fun x => Part.some (f x)) ρ = Part.some (t.run M f ρ) := by
  induction t with
  | ret t => rfl
  | branch p yes no hy hn => simp only [Body.run]; split <;> apply_assumption
  | call i arg next ih => simp only [Body.run, Part.bind_eq_bind, Part.bind_some, ih]; rfl

theorem solves_completes {f : Table S δ Id} (h : g.Solves M f) : g.Completes M δ f := by
  have e : g.bodyMap M δ (fun x => Part.some (f x)) = fun x => Part.some (f x) := by
    funext x
    exact (run_some M f (g.frame x).body (g.frame x).env).trans
      (congrArg Part.some (congrFun h x))
  exact fun x _ hv => (Part.mem_some_iff.mp (fix_le e.le x _ hv)).symm

theorem guarded {f : Table S δ Id} (h : g.Completes M δ f) (x : Key S δ)
    (hx : (g.denote M δ x).Dom) : g.step M f x = f x := by
  have le : g.denote M δ ≤ fun y => Part.some (f y) :=
    fun y _ hv => Part.mem_some_iff.mpr (h y _ hv).symm
  have hv := Part.get_mem hx
  have e : g.step M (g.denote M δ) = g.denote M δ := fix_eq (g.bodyMap M δ)
  have hm := (g.step_continuous M δ).monotone le x
  rw [e] at hm
  have result := hm _ hv
  simp only [Group.step, run_some, Part.mem_some_iff] at result
  exact result.symm.trans (h x _ hv).symm

private theorem dom_run (f : Table S δ Part) {P : Key S δ → Prop}
    (hf : ∀ x, P x → (f x).Dom) (t : Body F S Γ b) (ρ : Env δ Γ)
    (h : t.calls M P ρ) : (t.run M f ρ).Dom := by
  induction t with
  | ret t => trivial
  | branch p yes no hy hn =>
    simp only [Body.calls, Body.run] at h ⊢
    split at h <;> simp_all
  | call i arg next ih =>
    exact Part.bind_dom.mpr ⟨hf _ h.1, ih _ (h.2 _)⟩

theorem eval_isSome {μ : Key S δ → Nat} (h : g.Decreases M (fun x y => μ x < μ y))
    (depth : Nat) (x : Key S δ) (hx : μ x < depth) : (g.eval M δ depth x).isSome := by
  induction depth generalizing x with
  | zero => exact (Nat.not_lt_zero _ hx).elim
  | succ d ih =>
    rw [← Part.ofOption_dom, Group.eval, Group.step, ← run_option]
    apply dom_run M _ _ _ _ (h x)
    exact fun y hy => (Part.ofOption_dom _).mpr (ih y (Nat.lt_of_lt_of_le hy (Nat.le_of_lt_succ hx)))

theorem total_of_decreases {r : Key S δ → Key S δ → Prop}
    (wf : WellFounded r) (h : g.Decreases M r) : g.Total M δ := by
  intro x
  induction x using wf.induction with
  | h x ih =>
    have e : g.step M (g.denote M δ) = g.denote M δ := fix_eq (g.bodyMap M δ)
    rw [← e]
    exact dom_run M _ ih _ _ (h x)

end Silmaril.Logic.Lem.Recursion.Proofs
