module

import Silmaril.Computability.Collatz.Thms

namespace Silmaril.Computability.Collatz

example : step 3 = 10 ∧ acceleratedStep 3 = 5 ∧ iterate 2 3 = 5 := by decide

example : iterate 6 3 = 2 ∧ iterate 7 3 = 1 := by decide

example : haltsWithin 0 1 = true ∧ haltsWithin 0 2 = false := by decide

example : haltsWithin 6 3 = false ∧ haltsWithin 7 3 = true := by decide

example : EmitsAtLeast 3 :=
  .next (.next (.next .zero ⟨0, rfl⟩) ⟨1, rfl⟩) ⟨7, rfl⟩

example : iterateUnlessOne 1 2 = some 1 ∧ iterateUnlessOne 2 2 = none := by decide

example : checkCycle ⟨0, 1⟩ = false ∧ checkCycle ⟨3, 0⟩ = false := by decide

example : iterate 3 2 = 2 ∧ checkCycle ⟨2, 3⟩ = false := by decide

example : diagonal 0 = [⟨1, 1⟩] ∧ diagonal 2 = [⟨1, 3⟩, ⟨2, 2⟩, ⟨3, 1⟩] := by decide

example : searchWithin 0 = none ∧ searchWithin 12 = none := by decide

end Silmaril.Computability.Collatz
