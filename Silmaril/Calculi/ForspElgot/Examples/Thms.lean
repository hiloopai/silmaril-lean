module

public import Silmaril.Calculi.ForspElgot.Examples.Defs
public import Silmaril.Calculi.ForspElgot.Relational.Thms
public import Silmaril.Calculi.ForspTyped.Examples.Thms
import Silmaril.Proofs.Calculi.ForspElgot.Examples

/-! # Value extraction, nondeterministic effects and recursive programs -/

public section
namespace Silmaril.Calculi.ForspElgot.Examples

open Forsp
open scoped Elgot.Nondet

/-- Success returns 42 and leaves the original stack intact. Refusal skips the quotation
and exposes the changed world. Disabling the word removes both outcomes. -/
theorem askThenQuote_iff (enabled : Bool) (stack : List A.Value)
    (r : Except (Fault String) A.Value × A.Store) :
    r ∈ₘ ((guest enabled).expression askThenQuote).run.run (initial stack) ↔
      enabled = true ∧
        (r = (.ok (.data 42), { initial stack with world := 1 }) ∨
          r = (.error (.primitive "refused"), { initial stack with world := 2 })) :=
  Proofs.askThenQuote_iff enabled stack r

/-- Empty code succeeds as a command. Reading a value from an empty stack faults. -/
example : ((guest false).expression .nil).run.run (initial []) =
    pure (.error .underflow, initial []) := by
  simp [Interpretation.expression, denoteValue, valueResult]
  rfl

open Reference
open Forsp.Examples (factorial omega)

/-- The reference factorial prints its answer and leaves nothing to pop. -/
theorem factorial_five :
    ∃ out, .ok out ∈ₘ denoteConfig rules (relational (graph handler)) (start (factorial 5)) ∧
      out.stack = [] ∧ out.world.output = [.data 120] := by
  obtain ⟨out, run, obs⟩ := Forsp.Examples.factorial_five
  exact ⟨out, (mem_denoteConfig _ _ _ _).mpr ⟨_, run⟩, obs⟩

/-- Self-application yields no powerset observation for any initial input. -/
theorem omega_empty (input : List Value) (o : ForspTyped.Partial.Outcome String Int64 Prim World) :
    ¬ o ∈ₘ denoteConfig rules (relational (graph handler)) (start omega input) :=
  (empty_iff_diverges rules handler (label omega 1).1 (start omega input).store).mpr
    (ForspTyped.Examples.omega_diverges input) o

end Silmaril.Calculi.ForspElgot.Examples
