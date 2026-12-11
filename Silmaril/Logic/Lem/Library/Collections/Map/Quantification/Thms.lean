module

public import Silmaril.Logic.Lem.Library.Collections.Map.Quantification.Defs
public import Silmaril.Logic.Lem.Library.Collections.Map.Thms
import Silmaril.Proofs.Logic.Lem.Library.Collections.Map.Quantification

/-! # When quantifying over all pairs agrees with quantifying over entries -/

public section
namespace Silmaril.Logic.Lem.Library.Collections.Map

variable {K V : Type} (m : Table K V) (P : K → V → Prop)

theorem allPairs_iff : allPairs m P ↔ allEntries m P ∧ graph m = Set.univ :=
  Proofs.allPairs_iff m P

theorem anyPair_iff : anyPair m P ↔ anyEntry m P ∨ graph m ≠ Set.univ := by
  classical
  rw [anyPair, allPairs_iff, not_and_or]; simp [allEntries, anyEntry]

theorem all_agrees_iff :
    (∀ P, allPairs m P ↔ allEntries m P) ↔ graph m = Set.univ := by
  refine ⟨fun h => ((allPairs_iff m _).mp ((h (fun _ _ => True)).mpr fun _ _ => trivial)).2, ?_⟩
  intro e P; simp [allPairs_iff, e]

theorem any_agrees_iff :
    (∀ P, anyPair m P ↔ anyEntry m P) ↔ graph m = Set.univ := by
  refine ⟨fun h => ?_, fun e P => by simp [anyPair_iff, e]⟩
  simpa [anyPair_iff, anyEntry] using h (fun _ _ => False)

theorem graph_ne_univ [Nonempty K] [Nontrivial V] : graph m ≠ Set.univ :=
  Proofs.graph_ne_univ m

/-- On pointed carriers, unrestricted and entrywise quantification agree
for every predicate exactly on total tables over a single value. -/
theorem graph_univ_iff [Nonempty K] [Nonempty V] :
    graph m = Set.univ ↔ domain m = Set.univ ∧ Subsingleton V :=
  Proofs.graph_univ_iff m

theorem not_allPairs [Nonempty K] [Nontrivial V] : ¬ allPairs m P :=
  fun h => graph_ne_univ m ((allPairs_iff m P).mp h).2

theorem anyPair_holds [Nonempty K] [Nontrivial V] : anyPair m P :=
  not_allPairs m _

end Silmaril.Logic.Lem.Library.Collections.Map
