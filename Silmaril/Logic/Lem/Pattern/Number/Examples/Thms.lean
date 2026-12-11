module

public import Silmaril.Logic.Lem.Pattern.Number.Thms
public import Silmaril.Logic.Lem.Pattern.Number.Examples.Defs
import Silmaril.Proofs.Logic.Lem.Pattern.Number.Examples

/-! # Signed offset branches of the linked source and their two induced readings -/

public section
namespace Silmaril.Logic.Lem.Pattern.Number.Examples

/-- HOL4 and Isabelle selections separately implement the source priority. -/
theorem equation (isa : Bool) (x : BitVec 32) : priority isa x = ordered x :=
  Proofs.equation isa x

/-- The two tests and successive subtractions emitted by the pinned
matrix compiler have exactly the same result, including at negative inputs. -/
theorem split_eq (x : BitVec 32) : splitAtSeven x = ordered x := Proofs.split_eq x

theorem targets (V : HOL4.FromLem.Family.Vocabulary 0) (stem : String) (x : BitVec 32) :
    asWords false ((ref false).readHOL4 (saved false) V stem Fin.elim0) x = splitAtSeven x ∧
    asWords true ((ref true).readIsabelle (saved true) Fin.elim0) x = splitAtSeven x := by
  rw [Shallow.Value.readHOL4_eq, Shallow.Value.readIsabelle_eq, split_eq]
  exact ⟨equation false x, equation true x⟩

example (isa : Bool) :
    priority isa 6#32 = 6#32 ∧ priority isa 7#32 = 0#32 ∧ priority isa 14#32 = 7#32 ∧
    priority isa 15#32 = 0#32 ∧ priority isa 16#32 = 1#32 := by
  simp only [equation]; decide +kernel

/-- Unsigned comparison would enter the first branch on −1. -/
example (isa : Bool) :
    (15#32).ule (-1#32) = true ∧ priority isa (-1#32) = -1#32 ∧
    priority isa (-1#32) ≠ -1#32 - 15#32 := by
  simp only [equation]; decide +kernel

end Silmaril.Logic.Lem.Pattern.Number.Examples
