module

public import Silmaril.SSA.AlgebraicExamples.Defs

public section
namespace Silmaril.Proofs.SSA.AlgebraicExamples
open Silmaril.SSA.AlgebraicExamples Silmaril.SSA.AlgebraicSimulation
open Diamond

variable {S : Signature} {X Y Z W E : Type}
  (arm : Bool → Term S.pure X Y) (join : Term S.pure Y Z) (M : Model S W E)

private inductive At : (branched (W := W) arm join).Live →
    (eager (W := W) arm join).Live → Prop
  | entry (b : Bool) (x : X) (w : W) :
      At (⟨.entry, b, x⟩, w) (⟨(), x, b⟩, w)
  | side (b : Bool) (x : X) (w : W) :
      At (⟨.arm b, x⟩, w) (⟨(), x, b⟩, w)
  | merge (b : Bool) (x : X) (w : W) :
      At (⟨.join, (arm b).eval M.pure x⟩, w) (⟨(), x, b⟩, w)

private def remaining : Label → Nat
  | .entry => 2
  | .arm _ => 1
  | .join => 0

theorem diamond : Holds M (comparison arm join) := by
  refine Holds.of_certificate (rel := At arm join M) (r := fun p => remaining p.1.1) ?_ ?_
  · intro a b h log
    cases h with
    | entry b x w => exact ⟨0, ⟨.side b x w, List.append_nil log⟩, .inr (Nat.lt_succ_self 1)⟩
    | side b x w => exact ⟨0, ⟨.merge b x w, List.append_nil log⟩, .inr Nat.zero_lt_one⟩
    | merge b x w => cases b <;> exact ⟨1, rfl, .inl Nat.zero_lt_one⟩
  · rintro ⟨b, x⟩ w _; exact .entry b x w

theorem guard_needed : ¬ Holds model (divide fun _ => True) := by
  intro h
  have bad := (h 0 () trivial).exit_eq (z := (0, [])) (y := (1, [])) ⟨1, rfl⟩ ⟨1, rfl⟩
  cases bad

theorem order_matters : ¬ Holds model reordered := by
  intro h
  have bad := (h () () trivial).exit_eq (z := ((), [false, true])) (y := ((), [true, false]))
    ⟨1, rfl⟩ ⟨1, rfl⟩
  cases bad

end Silmaril.Proofs.SSA.AlgebraicExamples
