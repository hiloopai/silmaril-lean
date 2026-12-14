module

public import Silmaril.Calculi.Forth.Control.RTL.Defs
public import Silmaril.Calculi.Forth.Control.Thms
public import Silmaril.Calculi.ForspControlCategory.RTL.Thms

/-! # Transfer the exact image of the register translation via positional SSA -/

public section
namespace Silmaril.Calculi.Forth.Control.RTL.Proofs

open Silmaril.SSA.LambdaRTL CFG.Cyclic
open ForspControlCategory.RTL (outcomes)

variable {V K F α : Type} [DecidableEq V] (m : Model F Option α) (exit : K → Nat)
  {σ : V → α} {xs : List (Cell α)} {out : Store α (V → α)}

private theorem image (r : Isotope.LambdaSSA.Region (StatefulSSA.Instr V F))
    (Q : Transfer V K α → Prop)
    (h : ∀ out, (∃ n, Forsp.run ForspControl.rules (ForspControl.RTL.handler m) n
        (.start (.list (ForspControl.region 0 r)) ForspControl.library [] σ) = .done out) ↔
      ∃ j a τ, Q (j, a, τ) ∧
        out = ⟨ForspControl.library, [ForspControl.box (ForspControl.transfer (exit j) (.atom a))], τ⟩) :
    (∃ n, Effects.run rules (handler m) n (.start (openCode (region r)) xs σ) = .inl (.ok out)) ↔
      ∃ j a τ, Q (j, a, τ) ∧ out = ⟨.jump (exit j) (.atom a) :: xs, τ⟩ := by
  have via (o) := (ForspControlCategory.run_region_iff (input := ForspControl.RTL.input)
    (xs := []) (s := σ) (out := o) (StatefulSSA.runInstr m) r).symm.trans (h o)
  refine (run_region_iff (StatefulSSA.runInstr m) r).trans ?_
  constructor
  · rintro ⟨k, x, τ, ev, eq⟩
    obtain ⟨j, a, t, src, shape⟩ := (via _).mp ⟨k, x, τ, ev, rfl⟩
    obtain ⟨rfl, rfl, rfl⟩ := ForspControlCategory.output_inj shape
    exact ⟨j, a, _, src, eq⟩
  · rintro ⟨j, a, τ, src, eq⟩
    obtain ⟨k, x, t, ev, shape⟩ := (via _).mpr ⟨j, a, τ, src, rfl⟩
    obtain ⟨rfl, rfl, rfl⟩ := ForspControlCategory.output_inj shape
    exact ⟨_, _, _, ev, eq⟩

variable [DecidableEq K]

theorem run_named (r : Region V K F) :
    (∃ n, Effects.run rules (handler m) n (.start (named exit r) xs σ) = .inl (.ok out)) ↔
      ∃ j a τ, r.evalRTL m σ = some (j, a, τ) ∧ out = ⟨.jump (exit j) (.atom a) :: xs, τ⟩ :=
  image m exit _ (fun o => r.evalRTL m σ = some o) (fun _ => ForspControlCategory.RTL.run_named m exit r)

theorem run_graph (g : CFG V K F) :
    (∃ n, Effects.run rules (handler m) n (.start (graph exit g) xs σ) = .inl (.ok out)) ↔
      ∃ j a τ, (σ, (j, a, τ)) ∈ outcomes m g ∧ out = ⟨.jump (exit j) (.atom a) :: xs, τ⟩ :=
  image m exit _ (fun o => (σ, o) ∈ outcomes m g) (fun _ => ForspControlCategory.RTL.run_graph m exit g)

end Silmaril.Calculi.Forth.Control.RTL.Proofs
