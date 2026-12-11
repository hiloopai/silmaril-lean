module

public import Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy.Finite.Examples.Defs
public import Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy.Finite.Powerset.Thms
public import Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy.Examples.Thms
import Silmaril.Proofs.SSA.LambdaRTL.CFG.Cyclic.Adequacy.Finite.Examples

/-! # Exact outcome sets of normalized nondeterministic and partial loops -/

public section
namespace Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy.Examples

open Powerset Paths Comparison Silmaril.Semantics.NondeterministicTrace

/-- Choosing the increment exactly `n` times gives the return `(true, n)`.
No path can return the internal label. -/
theorem enumeration (label : Bool) (n : Nat) :
    RunsRTL choices.val enumerate (input 0) obs (label, n) ↔ label = true :=
  Proofs.enumeration label n

/-- A single model, input and graph admit infinitely many different
finite returns after packet normalization. -/
theorem normalized_enumeration (label : Bool) (n : Nat) :
    RunsSSA choices.val (version enumerate).graph (fun x => input 0 x.1) (label, n) ↔ label = true :=
  (version_iff choices enumerate _ _).trans (enumeration label n)

theorem least_enumeration (label : Bool) (n : Nat) :
    ((label, n), .unit) ∈ ssaLeast TraceView.sets choices.val (version enumerate).graph
      (fun x => input 0 x.1) .unit ↔ label = true :=
  (ssaLeast_iff _ _ _ _).trans (normalized_enumeration label n)

/-- The deterministic loop has exactly one finite outcome, for every input. -/
theorem partial_paths (n : Nat) (r : Nat × Nat) :
    (r, .unit) ∈ ssaPaths TraceView.part partialCounter.val (version counted).graph
      (fun x => input n x.1) .unit ↔ r = (1, n + 1) := by
  rw [ssaAdequate, ssaLeast_eq, normalized_value]
  exact Part.mem_some_iff

end Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy.Examples
