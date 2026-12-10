module

public import Silmaril.SSA.LambdaRTL.StatefulSSA.Defs
public import Silmaril.SSA.LambdaRTL.CFG.Cyclic.Fuel.Thms
import Silmaril.Proofs.SSA.LambdaRTL.StatefulSSA.Correctness

/-! # Forward simulation of successful λRTL executions

These results preserve the exit up to the supplied numbering, the argument
and the complete store. Choose an injective numbering to distinguish all
external labels. No freshness or single-assignment hypothesis is needed.
-/

public section

namespace Silmaril.SSA.LambdaRTL.StatefulSSA

open Silmaril.Isotope.LambdaSSA.Semantics (Env)
open Silmaril.Isotope.LambdaSSA.Semantics.Region (Eval)

variable {V K F α : Type} [DecidableEq V] [DecidableEq K] (m : Model F Option α)
  (env : Env α) (exit : K → Nat) {σ : V → α} {out : CFG.Cyclic.Transfer V K α}

/-- Named, acyclic regions with nonrecursive joins. -/
theorem region_eval {r : Region V K F} (h : r.evalRTL m σ = some out) :
    Eval (step m) env (region exit r) σ (exit out.1) (.atom out.2.1) out.2.2 :=
  Proofs.region_eval m env exit h

/-- Full-table cyclic execution at any successful budget. -/
theorem graph_eval {g : CFG V K F} {fuel : Nat} (h : CFG.Cyclic.runFuel m g fuel σ = some out) :
    Eval (step m) env (graph exit g) σ (exit out.1) (.atom out.2.1) out.2.2 :=
  Proofs.graph_eval m env exit h

/-- Every finite outcome of the unbounded partial-function semantics. -/
theorem graph_mem {g : CFG V K F} (h : out ∈ CFG.Cyclic.run (CFG.Cyclic.toPartModel m) g σ) :
    Eval (step m) env (graph exit g) σ (exit out.1) (.atom out.2.1) out.2.2 := by
  obtain ⟨_, hf⟩ := (CFG.Cyclic.mem_run_iff_runFuel m g σ out).mp h
  exact graph_eval m env exit hf

end Silmaril.SSA.LambdaRTL.StatefulSSA
