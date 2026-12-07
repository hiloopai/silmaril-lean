module

public import Silmaril.Cerberus.Bmc.Cat.GuardedRecurrence.Defs
import Silmaril.Proofs.Cerberus.Bmc.Cat.GuardedRecurrence.Correctness

public section
namespace Silmaril.Cerberus.Bmc.Cat

/-- Every active step must increase the rank. -/
theorem Matrix.checkStrictRank_iff {n m : Nat} (s : Matrix n)
    (active : Fin n → Bool) (rank : Fin n → Fin m) :
    s.checkStrictRank active rank = true ↔ ∀ a b, (s.guard active).Holds a b → rank a < rank b :=
  strictRankProof s active rank

/-- A single active column suffices: recursive premises keep the target
fixed and strictly increase the source's rank. -/
theorem Matrix.guardedColumn_iff_plus {n m : Nat} {h s : Matrix n} {active : Fin n → Bool}
    {rank : Fin n → Fin m} (a b : Fin n) (eqs : h.GuardedColumn s active b)
    (check : s.checkStrictRank active rank = true)
    (aa : active a = true) (ab : active b = true) :
    h.Holds a b ↔ (s.guard active).plus.Holds a b :=
  recurrenceClosureProof a b eqs check aa ab

/-- The guarded left-step equations determine the positive closure on active
pairs under a checked rank. Inactive cells of the supplied solution may
be arbitrary; this theorem identifies only its active restriction. -/
theorem Matrix.guardedRecurrence_iff_plus {n m : Nat} {h s : Matrix n} {active : Fin n → Bool}
    {rank : Fin n → Fin m} (eqs : h.GuardedRecurrence s active)
    (check : s.checkStrictRank active rank = true) (a b : Fin n)
    (aa : active a = true) (ab : active b = true) :
    h.Holds a b ↔ (s.guard active).plus.Holds a b :=
  Matrix.guardedColumn_iff_plus a b (eqs b ab) check aa ab

end Silmaril.Cerberus.Bmc.Cat
