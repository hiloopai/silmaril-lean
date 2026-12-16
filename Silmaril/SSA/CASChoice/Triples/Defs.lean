module

public import Silmaril.SSA.CASChoice.Runs.Thms

@[expose] public section
namespace SSA.CASChoice

open RAV
variable {A : Type}

/-- At a given result, memory part and input view, the truth of a
postcondition is determined by finitely many timestamps. The set may
depend on all three. Nominal finite support alone does not suffice. -/
def FiniteView (Q : Set (Bit × RA.View A × Mem A)) : Prop :=
  ∀ b V p, ∃ D : Finset A, ∀ U, (∀ a ∈ D, U.ts a = V.ts a) →
    ((b, U, p) ∈ Q ↔ (b, V, p) ∈ Q)

end SSA.CASChoice
