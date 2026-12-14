module

public import Silmaril.Calculi.Forth.Control.RTL.Defs
public import Silmaril.Calculi.Forth.Control.Institution.Thms
public import Silmaril.Calculi.ForspControlCategory.RTL.Thms
import Silmaril.Proofs.Calculi.Forth.Control.RTL

/-! # Full register files, successful mutable executions and graph equations -/

@[expose] public section
namespace Silmaril.Calculi.Forth.Control.RTL

open Silmaril.SSA.LambdaRTL CFG.Cyclic
open Silmaril.Logic.Institution
open ForspControlCategory.RTL (outcomes)

variable {V K F α : Type} [DecidableEq V] [DecidableEq K] (m : Model F Option α) (exit : K → Nat)
  {σ : V → α} {xs : List (Cell α)} {out : Store α (V → α)}

theorem run_named (r : Region V K F) :
    (∃ n, Effects.run rules (handler m) n (.start (named exit r) xs σ) = .inl (.ok out)) ↔
      ∃ j a τ, r.evalRTL m σ = some (j, a, τ) ∧ out = ⟨.jump (exit j) (.atom a) :: xs, τ⟩ :=
  Proofs.run_named m exit r

/-- The least mutable graph solution observes the entire final file. -/
theorem run_graph (g : CFG V K F) :
    (∃ n, Effects.run rules (handler m) n (.start (graph exit g) xs σ) = .inl (.ok out)) ↔
      ∃ j a τ, (σ, (j, a, τ)) ∈ outcomes m g ∧ out = ⟨.jump (exit j) (.atom a) :: xs, τ⟩ :=
  Proofs.run_graph m exit g

/-- The two budgets can differ. -/
theorem run_graph_fuel (g : CFG V K F) :
    (∃ n, Effects.run rules (handler m) n (.start (graph exit g) xs σ) = .inl (.ok out)) ↔
      ∃ j a τ, (∃ fuel, runFuel m g fuel σ = some (j, a, τ)) ∧ out = ⟨.jump (exit j) (.atom a) :: xs, τ⟩ := by
  rw [run_graph]
  simp only [ForspControlCategory.RTL.mem_outcomes]

def profile : Profile α (StatefulSSA.Instr V F) where
  target := ⟨_, ⟨V → α, fun _ => .unit, StatefulSSA.step m⟩,
    Effects.graph (handler m), handler_exact (StatefulSSA.runInstr m)⟩
  names := id

/-- The single-argument entry convention adds an unused input.
Register reads use the world. -/
def translateGraph (φ : Observational.Sentence (CFG V K F)) :
    Institution.Sentence (signature α (StatefulSSA.Instr V F)) :=
  compileSentence α (φ.map (StatefulSSA.graph exit))

/-- Distinct label numbers ensure both refinement and equality reflect. -/
theorem graph_sat (inj : Function.Injective exit) (φ : Observational.Sentence (CFG V K F)) :
    (profile m).model.Sat (entries α) (translateGraph exit φ) ↔ φ.Holds (outcomes m) :=
  ((profile m).satisfaction _).trans
    (((ForspControlCategory.RTL.profile m).satisfaction (φ.map (StatefulSSA.graph exit))).symm.trans
      (ForspControlCategory.RTL.graph_sat m exit inj φ))

end Silmaril.Calculi.Forth.Control.RTL
