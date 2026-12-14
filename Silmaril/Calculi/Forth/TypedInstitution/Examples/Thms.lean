module

public import Silmaril.Calculi.Forth.TypedInstitution.Examples.Defs
import Silmaril.Proofs.Calculi.Forth.TypedInstitution.Examples.Theories

/-! Legal-input and unrestricted equations differ, even for finite words.
In a recursive dictionary, finite-result inclusion can be strict. -/

public section
namespace Silmaril.Calculi.Forth.TypedInstitution.Examples

open CategoryTheory Typed.Examples

example : (erase .general small).map (dup.hom ≫ chooseSeven.hom) =
    Institution.arrow (X := small.alphabet) [.prim (), .branch () ()] := rfl

theorem legal : linked.Sat (Dialect.operational Kind) equation :=
  Proofs.Calculi.Forth.TypedInstitution.Examples.legal

theorem unrestricted : ¬ linked.erase.Sat (Dialect.raw Kind) equation.erase :=
  Proofs.Calculi.Forth.TypedInstitution.Examples.unrestricted

/-- A non-identity dictionary-name map translates the public theorem. -/
example : concrete.Sat (Dialect.operational Kind) (translate link equation) :=
  (Model.satisfaction _ link concrete equation).mpr legal

/-- Ranked public calls can be interpreted compositionally in a recursive dialect. -/
theorem compositional : linked.Sat (Dialect.denotational Kind) (equation.expand small_expandable) := by
  rw [← Dialect.satisfaction_iff, ← Model.include_sat, Sentence.include_expand]
  exact legal

theorem recurse_empty : concrete.behavior (Dialect.operational Kind) recurse = ∅ :=
  Proofs.Calculi.Forth.TypedInstitution.Examples.recurse_empty

theorem strict_refinement :
    concrete.Sat (Dialect.operational Kind) ⟨[], [], .le recurse (.skip [])⟩ ∧
      ¬ concrete.Sat (Dialect.operational Kind) ⟨[], [], .le (.skip []) recurse⟩ := by
  simp only [Model.Sat, Silmaril.Logic.Institution.Observational.Sentence.Holds, recurse_empty]
  exact ⟨Set.empty_subset _, fun h => h (a := ([], .ok [])) ⟨.nil, .halt rfl⟩⟩

/-- The finite inclusion is proper in this dictionary. -/
theorem no_expansion : ¬ ∃ a : Arrow .finite dialect.sig [] [], a.include = recurse := by
  rintro ⟨a, eq⟩
  have hc : a.code = [.call .loop] := congrArg (Arrow.code (k := .general)) eq
  exact loop_not_finite [] (hc ▸ a.expands rfl)

end Silmaril.Calculi.Forth.TypedInstitution.Examples
