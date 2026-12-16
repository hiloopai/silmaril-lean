module

public import Silmaril.SSA.AssertionIdeas.Worked.Defs

/-! # Forwarding and jump threading on the source terms of §5.10 -/

public section
namespace Silmaril.Proofs.SSA.AssertionIdeas.Worked

open Silmaril.SSA.AssertionIdeas Silmaril.SSA.AssertionIdeas.Worked
open Silmaril.SSA.AssertionPowerset

variable {L V X Y : Type} [DecidableEq L] (isz : V → Bool)
  (f : X → Beh (Heap L V) Y) (l : L) (zero : V) (v : X)

theorem run_original :
    run isz f l zero v original = Examples.tested l zero (f v) isz := by
  have branch (y : Y) (x : V) :
      Sum.elim (fun _ : Unit => ret (H := Heap L V) (Sum.inl y)) (fun _ : Unit => ret (Sum.inr y))
        (if isz x then .inl () else .inr ()) = ret (if isz x then .inl y else .inr y) := by
    cases isz x <;> rfl
  simp only [run, original, SSA.Interp.interpL, SSA.Interp.interpP, SSA.Interp.var]
  change (seq (Heap.write l zero) fun _ => seq (f v) fun y => seq (Heap.read l) fun x =>
    Sum.elim (fun _ : Unit => ret (Sum.inl y)) (fun _ : Unit => ret (Sum.inr y))
      (if isz x then .inl () else .inr ())) = _
  simp only [branch, Examples.tested]

theorem run_optimized :
    run isz f l zero v optimized = Examples.forwarded l zero (f v) := by
  simp only [run, optimized, SSA.Interp.interpL, SSA.Interp.interpP, SSA.Interp.var]
  rfl

/-- The right exit is impossible, and the left preserves the call
postcondition, the zero cell and the arbitrary frame. -/
theorem correct {P F : Set (Heap L V)} {Q : Post (Heap L V) Y}
    (hz : isz zero = true) (loc : Local (f v)) (ok : P ⊆ raw (f v) Q) :
    Equation (Examples.pre l P F) (run isz f l zero v original) (run isz f l zero v optimized)
      (Examples.exits l zero Q F) := by
  rw [run_original, run_optimized]
  exact Examples.worked l zero isz hz loc ok F

end Silmaril.Proofs.SSA.AssertionIdeas.Worked
