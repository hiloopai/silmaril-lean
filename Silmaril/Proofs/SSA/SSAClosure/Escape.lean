module

public import Silmaril.SSA.SSAClosure.Examples.Escape.Defs

/-! Typed and untyped versions of the same escaping-continuation example. -/

public section

namespace SSA.Closure.Escape.Proofs

open Parameters.Higher.Examples (Block escape)

theorem saved_fields :
    Scope.fields (escape false) all bind (some .saved) = [bind (some .maker)] := by
  rfl

private def produce (x : Nat) : Call schema machine.ground :=
  .enter maker () (x, Datum.saved receiver .unit)

private def use (x : Nat) : Call schema machine.ground :=
  .enter receiver () (Datum.saved saved (.pair .unit (.atom x)))

private def read (x : Nat) : Call schema machine.ground :=
  .enter saved ((), x) (0 : Nat)

private theorem main (x : Nat) :
    program.main.eval machine ((), x) = {Sum.inr (produce x)} := by rfl'

private theorem produced (x : Nat) :
    program.next machine (produce x) = {Sum.inr (use x)} := by rfl'

private theorem used (x : Nat) :
    program.next machine (use x) = {Sum.inr (read x)} := by rfl'

private theorem done (x : Nat) :
    program.next machine (read x) = {Sum.inl x} := by rfl'

theorem saved_value (x : Nat) : program.results machine ((), x) = {x} := by
  ext v
  unfold Program.results
  erw [main x]
  simp
  erw [Program.runs_unfold machine program, produced]
  simp
  erw [Program.runs_unfold machine program, used]
  simp
  erw [Program.runs_unfold machine program, done]
  constructor
  · rintro (h | ⟨_, h, _⟩)
    · exact Sum.inl.inj h
    · cases h
  · exact fun h => .inl (congrArg Sum.inl h)

end SSA.Closure.Escape.Proofs
