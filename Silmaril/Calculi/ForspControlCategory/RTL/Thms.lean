module

public import Silmaril.Calculi.ForspControlCategory.RTL.Defs
import Silmaril.Proofs.Calculi.ForspControlCategory.Graphs

/-! # Reflection for the mutable λRTL compiler and finite graph comparisons -/

public section
namespace Silmaril.Calculi.ForspControlCategory.RTL

open Silmaril.SSA.LambdaRTL CFG.Cyclic
open Silmaril.Logic.Institution
open ForspControl (box transfer rules library)

variable {V K F α : Type} [DecidableEq V] [DecidableEq K] (m : Model F Option α)
  (exit : K → Nat) {σ : V → α} {xs : ForspControl.Code α (StatefulSSA.Instr V F)}
  {out : ForspControl.Store α (StatefulSSA.Instr V F) (V → α)}

theorem mem_outcomes (g : CFG V K F) (o : Transfer V K α) :
    (σ, o) ∈ outcomes m g ↔ ∃ n, runFuel m g n σ = some o :=
  Adequacy.Paths.rtlLeast_iff_runFuel g m σ o

/-- Exact image of the native evaluator for named regions with joins. -/
theorem run_named (r : Region V K F) :
    (∃ n, Forsp.run rules (ForspControl.RTL.handler m) n
      (.start (.list (ForspControl.RTL.region exit r)) library xs σ) = .done out) ↔
    ∃ j a τ, r.evalRTL m σ = some (j, a, τ) ∧
      out = ⟨library, box (transfer (exit j) (.atom a)) :: xs, τ⟩ :=
  Proofs.run_named m exit r

/-- All finite successful outputs of the original cyclic compiler. The
source is the least block solution, retaining the complete store. -/
theorem run_graph (g : CFG V K F) :
    (∃ n, Forsp.run rules (ForspControl.RTL.handler m) n
      (.start (.list (ForspControl.RTL.graph exit g)) library xs σ) = .done out) ↔
    ∃ j a τ, (σ, (j, a, τ)) ∈ outcomes m g ∧
      out = ⟨library, box (transfer (exit j) (.atom a)) :: xs, τ⟩ :=
  Proofs.run_graph m exit g

/-- With distinct external label numbers the shared Forsp model reflects
both equality and inclusion of native mutable graph behaviors. -/
theorem graph_sat (inj : Function.Injective exit) (φ : Observational.Sentence (CFG V K F)) :
    (profile m).model.Sat (translateGraph exit φ) ↔ φ.Holds (outcomes m) :=
  Proofs.graph_sat m exit inj φ

end Silmaril.Calculi.ForspControlCategory.RTL
