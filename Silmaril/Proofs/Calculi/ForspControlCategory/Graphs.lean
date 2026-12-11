module

public import Silmaril.Calculi.ForspControlCategory.RTL.Defs
import Silmaril.Proofs.Calculi.ForspControlCategory.RTL

/-! # Relating the least block solution, counted Forsp runs and satisfaction -/

public section
namespace Silmaril.Calculi.ForspControlCategory.RTL.Proofs

open Silmaril.SSA.LambdaRTL CFG.Cyclic
open Silmaril.Logic.Institution
open Isotope.LambdaSSA.Semantics (Env extend)
open Isotope.LambdaSSA.Semantics.Region (Eval)
open ForspControl (box transfer rules library)

variable {V K F α : Type} [DecidableEq V] [DecidableEq K] (m : Model F Option α)
  (exit : K → Nat) {σ τ : V → α} {k : Nat} {v : Isotope.Value α}
  {xs : ForspControl.Code α (StatefulSSA.Instr V F)}
  {out : ForspControl.Store α (StatefulSSA.Instr V F) (V → α)}

private theorem image (g : CFG V K F) (env : Env α) :
    Eval (StatefulSSA.step m) env (StatefulSSA.graph exit g) σ k v τ ↔
      ∃ j a, (σ, (j, a, τ)) ∈ outcomes m g ∧ k = exit j ∧ v = .atom a := by
  constructor
  · intro h
    obtain ⟨fuel, j, a, run, hk, hv⟩ := graph_back h
    exact ⟨j, a, (Adequacy.Paths.rtlLeast_iff_runFuel g m σ _).mpr ⟨fuel, run⟩, hk, hv⟩
  · rintro ⟨j, a, h, rfl, rfl⟩
    obtain ⟨_, run⟩ := (Adequacy.Paths.rtlLeast_iff_runFuel g m σ _).mp h
    exact StatefulSSA.graph_eval m env exit run

theorem run_graph (g : CFG V K F) :
    (∃ n, Forsp.run rules (ForspControl.RTL.handler m) n
      (.start (.list (ForspControl.RTL.graph exit g)) library xs σ) = .done out) ↔
    ∃ j a τ, (σ, (j, a, τ)) ∈ outcomes m g ∧
      out = ⟨library, box (transfer (exit j) (.atom a)) :: xs, τ⟩ := by
  refine (run_region_iff (StatefulSSA.runInstr m) (StatefulSSA.graph exit g)).trans ?_
  constructor
  · rintro ⟨_, _, τ, h, eq⟩
    obtain ⟨j, a, mem, rfl, rfl⟩ := (image m exit g _).mp h
    exact ⟨j, a, τ, mem, eq⟩
  · rintro ⟨j, a, τ, mem, eq⟩
    exact ⟨_, _, τ, (image m exit g _).mpr ⟨j, a, mem, rfl, rfl⟩, eq⟩

theorem run_named (r : Region V K F) :
    (∃ n, Forsp.run rules (ForspControl.RTL.handler m) n
      (.start (.list (ForspControl.RTL.region exit r)) library xs σ) = .done out) ↔
    ∃ j a τ, r.evalRTL m σ = some (j, a, τ) ∧
      out = ⟨library, box (transfer (exit j) (.atom a)) :: xs, τ⟩ := by
  refine (run_region_iff (StatefulSSA.runInstr m) (StatefulSSA.region exit r)).trans ?_
  constructor
  · rintro ⟨_, _, τ, h, eq⟩
    obtain ⟨j, a, run, rfl, rfl⟩ := region_back h
    exact ⟨j, a, τ, run, eq⟩
  · rintro ⟨j, a, τ, run, eq⟩
    exact ⟨_, _, τ, StatefulSSA.region_eval m _ exit run, eq⟩

private theorem subset (inj : Function.Injective exit) (g h : CFG V K F) :
    (profile m).native.behavior (StatefulSSA.graph exit g) ⊆
      (profile m).native.behavior (StatefulSSA.graph exit h) ↔ outcomes m g ⊆ outcomes m h := by
  constructor
  · rintro sub ⟨σ, j, a, τ⟩ run
    have src := (image m exit g (extend ForspControl.RTL.input .unit)).mpr ⟨j, a, run, rfl, rfl⟩
    have tgt := @sub ((.unit, σ), (exit j, .atom a, τ)) src
    obtain ⟨l, b, mem, hk, hv⟩ := (image m exit h _).mp tgt
    cases inj hk
    cases hv
    exact mem
  · rintro sub ⟨⟨x, σ⟩, k, v, τ⟩ run
    obtain ⟨j, a, mem, hk, hv⟩ := (image m exit g _).mp run
    exact (image m exit h _).mpr ⟨j, a, sub mem, hk, hv⟩

theorem graph_sat (inj : Function.Injective exit) (φ : Observational.Sentence (CFG V K F)) :
    (profile m).model.Sat (translateGraph exit φ) ↔ φ.Holds (outcomes m) := by
  rw [translateGraph, Profile.satisfaction]
  cases φ with
  | le a b => exact subset m exit inj a b
  | eq a b =>
      simp only [Native.Sat, Observational.Sentence.map, Observational.Sentence.Holds, Set.Subset.antisymm_iff]
      exact and_congr (subset m exit inj a b) (subset m exit inj b a)

end Silmaril.Calculi.ForspControlCategory.RTL.Proofs
