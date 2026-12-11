module

public import Silmaril.Logic.Lem.Indreln.Examples.Arithmetic.Defs
public import Silmaril.Logic.Lem.Indreln.Examples.Thms
public import Silmaril.Logic.Lem.Indreln.Generation.Thms
import Silmaril.Proofs.Logic.Lem.Indreln.Examples.Arithmetic

/-! # Checked outputs for the explicitly linked indreln2 blocks -/

public section

namespace Silmaril.Logic.Lem.Indreln.Examples.Arithmetic

open Core Generation

attribute [local instance] Peano.types

theorem addition_eq (a b : Nat) : (addition a b).1 = a + b :=
  Proofs.addition_eq a b

theorem multiplication_eq (a b : Nat) : (multiplication a b).1 = a * b :=
  Proofs.multiplication_eq a b

/-- Agreement on the entire earlier environment, including the least addition predicate. -/
theorem runtime_eq : runtime = Compile.extend add Peano.model :=
  Proofs.runtime_eq

theorem addition_checked (a b : Nat) :
    check Peano.model eqs (addition a b).2 = some (triple a b (addition a b).1) :=
  (check_valid _ _ _ _).mpr (Proofs.addition_valid a b)

theorem multiplication_checked (a b : Nat) :
    check runtime eqs (multiplication a b).2 = some (triple a b (multiplication a b).1) :=
  (check_valid _ _ _ _).mpr (Proofs.multiplication_valid a b)

theorem addition_complete (a b c : Nat) :
    (addition a b).1 = c ↔ triple a b c ∈ add.denotes Peano.model Fin.elim0 0 := by
  rw [addition_eq, add_iff]

theorem multiplication_complete (a b c : Nat) :
    (multiplication a b).1 = c ↔ triple a b c ∈ mul.denotes runtime Fin.elim0 0 := by
  rw [multiplication_eq, runtime_eq, mul_iff]

end Silmaril.Logic.Lem.Indreln.Examples.Arithmetic
