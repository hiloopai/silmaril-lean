module
public import Silmaril.Formats.Sqlite.Integrity.Index.Defs
public import Silmaril.Formats.Sqlite.Integrity.Physical.Thms
import Silmaril.Proofs.Formats.Sqlite.Integrity.Physical

public section
namespace Silmaril.Proofs.Formats.Sqlite.Integrity

open Silmaril.Formats.Sqlite Silmaril.Formats.Sqlite.Integrity

theorem catalogOk_iff (db : Database) (objects : List Object) :
    catalogOk db objects = true ↔ CatalogValid db objects := by
  simp only [catalogOk, Bool.and_eq_true, decide_eq_true_eq, ownershipOk_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨root, names⟩, tables⟩, indexes⟩, owned⟩, roots⟩
    exact ⟨root, names, tables, indexes, owned, roots⟩
  · rintro ⟨root, names, tables, indexes, owned, roots⟩
    exact ⟨⟨⟨⟨⟨root, names⟩, tables⟩, indexes⟩, owned⟩, roots⟩

private theorem sorted (keys : List Key) : (keys.insertionSort (· ≤ ·)).Pairwise (· ≤ ·) :=
  List.pairwise_insertionSort (· ≤ ·) keys

private theorem isChain_and {α : Type} {R S : α → α → Prop} :
    ∀ {l : List α}, l.IsChain R → l.IsChain S → l.IsChain (fun a b => R a b ∧ S a b)
  | [], _, _ => by simp
  | [_], _, _ => by simp
  | _ :: _ :: _, r, s => by
    rw [List.isChain_cons_cons] at r s ⊢
    exact ⟨⟨r.1, s.1⟩, isChain_and r.2 s.2⟩

theorem indexOk_iff (db : Database) (objects : List Object) (index : Object × IndexDef) :
    indexOk db objects index = true ↔ IndexCorresponds db objects index := by
  unfold indexOk IndexCorresponds
  rw [sortBy_eq]
  generalize indexEntries db index = entries
  generalize expectedEntries db objects index = expected
  have perm := List.perm_insertionSort (· ≤ ·) expected
  simp only [Bool.and_eq_true, beq_iff_eq, adjacentOk_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨rfl, chain⟩
    exact ⟨perm, List.isChain_iff_pairwise.mp chain⟩
  · rintro ⟨entriesPerm, ascending⟩
    refine ⟨?_, ascending.isChain⟩
    refine List.Perm.eq_of_pairwise (le := (· ≤ ·)) ?_ ?_ (sorted expected)
      (entriesPerm.trans perm.symm)
    · intro a b _ _ ab ba; exact le_antisymm ab ba
    · exact ascending.imp le_of_lt

theorem uniqueOk_iff (db : Database) (objects : List Object) (index : Object × IndexDef) :
    uniqueOk db objects index = true ↔ UniqueHolds db objects index := by
  unfold uniqueOk UniqueHolds
  rw [sortBy_eq]
  generalize uniqueKeys db objects index = keys
  have perm := List.perm_insertionSort (· ≤ ·) keys
  cases index.2.unique
  · simp
  · simp only [Bool.not_true, Bool.false_or, forall_const, adjacentOk_iff, bne_iff_ne]
    rw [← perm.nodup_iff, List.nodup_iff_pairwise_ne]
    constructor
    · intro distinct
      have ordered := isChain_and (sorted keys).isChain distinct
      have : (keys.insertionSort (· ≤ ·)).Pairwise (· < ·) := List.isChain_iff_pairwise.mp
        (ordered.imp fun _ _ h => lt_of_le_of_ne h.1 h.2)
      exact this.imp ne_of_lt
    · intro distinct
      exact distinct.isChain

end Silmaril.Proofs.Formats.Sqlite.Integrity
