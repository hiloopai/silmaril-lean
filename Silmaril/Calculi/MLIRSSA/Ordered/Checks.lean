module

public import Silmaril.Calculi.MLIRSSA.Ordered.Examples.Checks
public import Silmaril.Calculi.MLIRSSA.Ordered.Exits.Thms

/-! # Clients of the ordered MLIR and SSA institutions -/

@[expose] public section

namespace Silmaril.MLIRSSA.Ordered.Examples

open Silmaril.SSA.CalculusInstitution
open Ordered.Institution

/-- Universal syntactic provability is strictly stronger than equality
in the standard buffer model for this pair. -/
theorem forwarding_not_provable : ¬ SSA.Eqv (lowerMemory (storeLoad 1)).up (lowerMemory (forward 1)).up :=
  fun h => forward_fails (validate (writeOnly 1) h)

abbrev dialect (n : Nat) : Institution.Signature (MLIR.MemRef.ValueType n) :=
  ⟨MLIR.MemRef.Op n⟩

def rewriteLoad (n : Nat) : Equation (blocks _) (dialect n) :=
  ⟨([args n], MLIR.MemRef.wordPorts n), ofStraight (storeLoad n), ofStraight (forward n)⟩

theorem rewrite_holds (n : Nat) :
    ((source _).room (dialect n)).Sat ⟨memory n⟩ (rewriteLoad n).native := by
  apply ((source _).sat_native _ _).2
  exact (satisfaction (memory n) _ _).1 (forward_validated n)

example (n : Nat) :
    (native.room (sig (dialect n).op)).Sat (standard (S := dialect n) (memory n))
      (linked (rewriteLoad n).native) :=
  (linked_satisfaction _ _).2 (rewrite_holds n)

example (n : Nat) :
    (interpretation (memory n)).interpL (Exits.tree (ofStraight (storeLoad n))).tr =
      (interpretation (memory n)).interpL (Exits.tree (ofStraight (forward n))).tr :=
  (Exits.tree_satisfaction _ _ _).2 ((satisfaction _ _ _).1 (forward_validated n))

end Silmaril.MLIRSSA.Ordered.Examples
