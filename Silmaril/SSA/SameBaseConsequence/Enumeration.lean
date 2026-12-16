module

public import Silmaril.SSA.SameBaseConsequence.Equations

/-! # The external orbit in Set -/

@[expose] public section

namespace Silmaril.SSA.SameBaseConsequence.Orbit

open CategoryTheory MonoidalCategory CartesianMonoidalCategory _root_.SSA

universe u
variable {K : IndexedElgotFreyd.{u} (Type u)} (I : Interp signature K)

/-- The base category contains this countable object. It need not be
the interpretation of any type in the signature. -/
abbrev Count := ULift.{u} ℕ

def enumerate : PUnit.{u+1} × Count.{u} ⟶ I.ty state :=
  ↾fun p => I.interpP (numeral p.2.down) p.1

/-- Pulling a body back along this map tests the entire orbit at once. -/
def along : PUnit.{u+1} × Count.{u} ⟶ PUnit.{u+1} × I.ty state :=
  lift (fst _ _) (enumerate I)

end Silmaril.SSA.SameBaseConsequence.Orbit
