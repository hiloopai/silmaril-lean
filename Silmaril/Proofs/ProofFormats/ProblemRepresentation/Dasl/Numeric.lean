module

public import Silmaril.ProofFormats.ProblemRepresentation.Dasl.Numeric.Defs
public import Silmaril.Logic.LinArith.Optimization.Thms
import Silmaril.Logic.Concrete.SExp.Thms
import Std.Data.String.ToInt

public section

namespace Silmaril.Proofs.ProofFormats.ProblemRepresentation.Dasl.Numeric

open Silmaril.Logic.LinArith
open Silmaril.ProofFormats.ProblemRepresentation.Dasl.Numeric

private theorem readSigned_signed (n : ℤ) : readSigned? (signed n) = some n := by
  simp [signed, readSigned?, Int.toInt?_repr]

private theorem readEntry_entryForm (entry : ℕ × ℤ) :
    readEntry? (entryForm entry) = some entry := by
  rcases entry with ⟨index, coefficient⟩
  simp [entryForm, readEntry?, readSigned_signed]

private theorem readEntries_entries (entries : List (ℕ × ℤ)) :
    entries.mapM (readEntry? ∘ entryForm) = some entries := by
  induction entries with
  | nil => rfl
  | cons _ _ ih => simp [List.mapM_cons, readEntry_entryForm, ih]

private theorem readRow_rowForm (row : Row) : readRow? (rowForm row) = some row := by
  rcases row with ⟨⟨entries, bound⟩, d, positive⟩
  simp [rowForm, readRow?, positive, readEntries_entries, readSigned_signed]

private theorem readObjective_objectiveForm (obj : Optimization.Objective) :
    readObjective? (objectiveForm obj) = some obj := by
  rcases obj with ⟨entries, d, positive⟩
  simp [objectiveForm, readObjective?, positive, readEntries_entries]

theorem readForm_problemForm (domain : Domain) (p : Problem) :
    readForm? domain (problemForm domain p) = some p := by
  have rows : (p.rows.map rowForm).mapM readRow? = some p.rows := by
    induction p.rows with
    | nil => rfl
    | cons _ _ ih => simp [List.mapM_cons, readRow_rowForm, ih]
  cases p
  simp_all [problemForm, readForm?, Silmaril.ProofFormats.DaslSyntax.taggedList, readObjective_objectiveForm]

theorem lp_satisfies_iff (p : Problem) (x : ℕ → ℚ) :
    p.toSource.lp.satisfies x ↔ ∀ row ∈ p.rows, row.Satisfies x := by
  have rowSat (row : Row) : row.numerators.Sat x ↔ row.Satisfies x := by
    have positive : (0 : ℚ) < (row.denominator : ℚ) := Nat.cast_pos.mpr row.positive
    exact (div_le_div_iff_of_pos_right positive).symm
  constructor
  · intro h row hr
    exact (rowSat row).mp (h row.numerators (List.mem_map_of_mem hr))
  · intro h row hr
    change row ∈ p.rows.map Row.numerators at hr
    obtain ⟨original, member, rfl⟩ := List.mem_map.mp hr
    exact (rowSat original).mpr (h original member)

theorem ilp_satisfies_iff (p : Problem) (x : Integer.Assignment) :
    p.toSource.ilp.satisfies x ↔ ∀ row ∈ p.rows, row.Satisfies x.toRat := by
  rw [← lp_satisfies_iff]
  exact ⟨fun h row hr => (Integer.holds_iff_rat row x).mp (h row hr),
    fun h row hr => (Integer.holds_iff_rat row x).mpr (h row hr)⟩

end Silmaril.Proofs.ProofFormats.ProblemRepresentation.Dasl.Numeric
