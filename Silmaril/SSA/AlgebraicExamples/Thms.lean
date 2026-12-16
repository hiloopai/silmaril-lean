module

public import Silmaril.SSA.AlgebraicExamples.Defs
import Silmaril.Proofs.SSA.AlgebraicExamples.Examples

/-! The diamond is uniform in the signature and model. The two
counterexamples each use the concrete, lawful model in Defs. -/

public section
namespace Silmaril.SSA.AlgebraicExamples
open AlgebraicSimulation

/-- No instruction equations are needed to speculate both pure arms. -/
theorem Diamond.valid {S : Signature} {X Y Z W E : Type}
    (arm : Bool → Term S.pure X Y) (join : Term S.pure Y Z) (M : Model S W E) :
    Holds M (Diamond.comparison arm join) :=
  Proofs.SSA.AlgebraicExamples.diamond arm join M

theorem divide_valid {E : Type} (M : Model signature Unit E) :
    Holds M (divide fun x => 0 < x) :=
  Holds.of_law (M := M) selfDivision rfl

theorem guard_needed : ¬ Holds model (divide fun _ => True) :=
  Proofs.SSA.AlgebraicExamples.guard_needed

theorem order_matters : ¬ Holds model reordered :=
  Proofs.SSA.AlgebraicExamples.order_matters

section Clients

/-- Add a second copy of every pure instruction. Only the first copy
inherits the equation. -/
private def extended : Signature where
  pure ts t := Bool × Arithmetic ts t
  ordered := Output
  laws e := e = selfDivision.map (fun op => (false, op))

private def embed : SigMap signature extended where
  pure op := (false, op)
  ordered := id
  preserves e h := by change e = selfDivision at h; subst e; rfl

example (M : Model extended Unit Bool) :
    Holds M ((divide fun x => 0 < x).map embed) :=
  (satisfaction embed M _).mpr (divide_valid (reduct embed M))

private def arms (b : Bool) : Term signature.pure Nat Nat :=
  if b then selfDivision.lhs else .wire id

private def test := Diamond.comparison (W := Unit) arms (.wire Nat.succ)

example : Holds model test := Diamond.valid arms (.wire Nat.succ) model

example : (test.source.driver model).run 3 ((test.source.enter (false, 7), ()), []) =
    some ((8, ()), []) := rfl

example : (test.target.driver model).run 1 ((test.target.enter (true, 7), ()), []) =
    some ((2, ()), []) := rfl

private def loop : Machine Unit Bool Unit := ⟨fun _ => ([], .inl ())⟩
private def stop : Machine Unit Bool Unit := ⟨fun _ => ([], .inr ())⟩

private theorem loops (n : Nat) : loop.advance n (.inl ((), [])) = .inl ((), []) := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

-- Unrestricted zero matches would relate the loop to the returning block.
example : ¬ Simulates loop stop (.inl ((), [])) (.inl ((), [])) := by
  intro h
  obtain ⟨n, hn⟩ := (h (.exit ((), []))).mpr ⟨1, rfl⟩
  rw [loops] at hn; cases hn

end Clients
end Silmaril.SSA.AlgebraicExamples
