module
public import Silmaril.Formats.Sqlite.Integrity.Index.Defs
public import Silmaril.Formats.Sqlite.Integrity.Physical.Thms
import Silmaril.Proofs.Formats.Sqlite.Integrity.Physical
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.List.Nodup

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

theorem indexOrderOk_iff (db : Database) (index : Object × IndexDef) :
    indexOrderOk db index = true ↔ IndexOrdered db index := by
  unfold indexOrderOk IndexOrdered
  simp only [adjacentOk_iff, decide_eq_true_eq]
  exact List.isChain_iff_pairwise

private theorem length_filterMap {α β : Type} (f : α → Option β) :
    ∀ l : List α, (∀ x ∈ l, f x ≠ none) → (l.filterMap f).length = l.length
  | [], _ => rfl
  | x :: l, h => by
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp (h x List.mem_cons_self)
    rw [List.filterMap_cons, hy, List.length_cons, List.length_cons,
      length_filterMap f l (fun z m => h z (List.mem_cons_of_mem _ m))]

/-- Distinct rowids give distinct expected entries: each ends with its rowid. -/
theorem expectedEntries_nodup {db : Database} {objects : List Object}
    {index : Object × IndexDef} {table : Object × TableDef}
    (found : indexTable? objects index.1 = some table)
    (rowids : (tableRows db table).Pairwise fun a b => a.rowid ≠ b.rowid) :
    (expectedEntries db objects index).Nodup := by
  unfold expectedEntries
  rw [found]
  refine rowids.filterMap _ ?_
  intro a b ne ea ha eb hb same
  simp only [expectedEntry, Option.map_eq_some_iff] at ha hb
  obtain ⟨ka, -, rfl⟩ := ha
  obtain ⟨kb, -, rfl⟩ := hb
  have tails : [((a.rowid.toInt : Int) : Scalar)] = [((b.rowid.toInt : Int) : Scalar)] :=
    (List.append_inj' same (by simp)).2
  have coe : ((a.rowid.toInt : Int) : Scalar) = ((b.rowid.toInt : Int) : Scalar) :=
    List.head_eq_of_cons_eq tails
  exact ne (Int64.toInt_inj.mp (WithBot.coe_inj.mp coe))

/-- Under the restricted exact keys, stock SQLite's two index checks (equal
counts, and every row's entry present) force multiset equality, once the
table's rowids are distinct. -/
theorem indexCorresponds_of_count_membership {db : Database} {objects : List Object}
    {index : Object × IndexDef} {table : Object × TableDef}
    (found : indexTable? objects index.1 = some table)
    (supported : KeysSupported db objects index)
    (rowids : (tableRows db table).Pairwise fun a b => a.rowid ≠ b.rowid)
    (count : IndexCountMatches db objects index) (membership : IndexMembership db objects index) :
    IndexCorresponds db objects index := by
  have nodup := expectedEntries_nodup found rowids
  have expectedLength : (expectedEntries db objects index).length = (tableRows db table).length := by
    unfold expectedEntries; rw [found]
    refine length_filterMap _ _ fun row mem => ?_
    have := supported.1 table found row mem
    simpa [expectedEntry] using this
  have entriesLength : (indexEntries db index).length =
      (db.cellsAt .index index.1.row.rootPage).length :=
    length_filterMap _ _ supported.2
  have counted := count table found
  exact ((nodup.subperm membership).perm_of_length_le (by omega)).symm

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
