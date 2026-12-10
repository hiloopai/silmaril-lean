module

public import Silmaril.Calculi.ForspTyped.Thms
public import Silmaril.Calculi.ForspTyped.Examples.Defs
import Silmaril.Proofs.Calculi.ForspTyped.Omega

/-! # Typed executions and untyped self-application -/

public section
namespace Silmaril.Calculi.ForspTyped.Examples

example : (shadow.denote ((), ())).2 = (9, 42, ()) := rfl
example : (higherOrder.denote ((), ())).2 = (20, ()) := rfl
example : ((conditional 0).denote ((), ())).2 = (22, ()) := rfl
example : ((conditional 1).denote ((), ())).2 = (11, ()) := rfl
example : (pairOfCodeAndData.denote ((), ())).2 = (7, ()) := rfl

example : observed shadow = some [.data 9, .data 42] := rfl
example : observed higherOrder = some [.data 20] := rfl
example : observed (conditional 0) = some [.data 22] := rfl
example : observed (conditional 1) = some [.data 11] := rfl
example : observed pairOfCodeAndData = some [.data 7] := rfl

/-- The higher-order combinator works for any semantic endofunction. -/
theorem twice_spec (f : one.Meaning → one.Meaning) :
    (twice.denote ((), f, ())).2.1 = f ∘ f := rfl

open Forsp.Reference
open Forsp.Examples (omega factorial)

/-- A terminating recursive computation including an observable output. -/
theorem factorial_five :
    ∃ out, Partial.denote rules (Forsp.graph handler) (label (factorial 5) 1).1
      (start (factorial 5)).store (.ok out) ∧ out.stack = [] ∧ out.world.output = [.data 120] := by
  obtain ⟨out, h, obs⟩ := Forsp.Examples.factorial_five
  exact ⟨out, Partial.adequacy.mpr ⟨_, h⟩, obs⟩

/-- Self-application has no finite success or fault, for any initial input. -/
theorem omega_empty (input : List Value) (r : Partial.Outcome String Int64 Prim World) :
    ¬ Partial.denote rules (Forsp.graph handler) (label omega 1).1 (start omega input).store r :=
  Proofs.omega_empty input r

theorem omega_diverges (input : List Value) :
    Forsp.Diverges rules (Forsp.graph handler) (start omega input) :=
  Partial.empty_iff_diverges.mp (omega_empty input)

/-- No output context and stack shape can type the closed self-application. -/
theorem omega_untypable {Δ : Ctx} {t : Shape} : ¬ WellTyped [] .nil omega Δ t :=
  Proofs.omega_untypable

end Silmaril.Calculi.ForspTyped.Examples
