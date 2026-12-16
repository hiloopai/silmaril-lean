module

public import Silmaril.SSA.AssertionIdeas.Worked.Defs
import Silmaril.Proofs.SSA.AssertionIdeas.Worked.Thms

/-! # Forwarding and jump threading on the source terms of §5.10 -/

public section
namespace Silmaril.SSA.AssertionIdeas.Worked

open Silmaril.SSA.AssertionIdeas Silmaril.SSA.AssertionIdeas.Worked
open Silmaril.SSA.AssertionPowerset

variable {L V X Y : Type} [DecidableEq L] (isz : V → Bool)
  (f : X → Beh (Heap L V) Y) (l : L) (zero : V) (v : X)

theorem run_original :
    run isz f l zero v original = Examples.tested l zero (f v) isz :=
  Proofs.SSA.AssertionIdeas.Worked.run_original isz f l zero v

theorem run_optimized :
    run isz f l zero v optimized = Examples.forwarded l zero (f v) :=
  Proofs.SSA.AssertionIdeas.Worked.run_optimized isz f l zero v

/-- The right exit is impossible, and the left preserves the call
postcondition, the zero cell and the arbitrary frame. -/
theorem correct {P F : Set (Heap L V)} {Q : Post (Heap L V) Y}
    (hz : isz zero = true) (loc : Local (f v)) (ok : P ⊆ raw (f v) Q) :
    Equation (Examples.pre l P F) (run isz f l zero v original) (run isz f l zero v optimized)
      (Examples.exits l zero Q F) :=
  Proofs.SSA.AssertionIdeas.Worked.correct isz f l zero v hz loc ok

end Silmaril.SSA.AssertionIdeas.Worked
