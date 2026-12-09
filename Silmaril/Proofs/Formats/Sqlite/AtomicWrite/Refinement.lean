module

public import Silmaril.Formats.Sqlite.AtomicWrite.Defs
public import Silmaril.Formats.Sqlite.File.PagePatch.Defs
import Silmaril.Formats.Sqlite.File.PagePatch.Thms
import Silmaril.Formats.Sqlite.WriteProfile.Thms

public section
namespace Silmaril.Proofs.Formats.Sqlite.AtomicWrite

open Silmaril.Formats Silmaril.Formats.Sqlite
open Silmaril.Formats.Sqlite.AtomicWrite
open Silmaril.Formats.Sqlite.WriteProfile

variable {DB Query Ret Err : Type}

theorem refine_trace {p : Policy Query} {m : Model DB Query Ret Err}
    {run : Bytes → Query → Except (Refusal Err) Ret → Bytes → Prop}
    {pre post : Bytes} {db : DB} {calls : List (Query × Except (Refusal Err) Ret)}
    (sound : Sound p m run) (ready : p.Ready pre) (rep : m.represents pre db)
    (history : Trace run pre calls post) :
    p.Ready post ∧ ∃ final, Trace m.Step db (committed calls) final ∧ m.represents post final := by
  induction history generalizing db with
  | nil => exact ⟨ready, db, .nil _, rep⟩
  | @cons s q result t calls u call _ ih =>
    have h := sound s q result t ready call
    cases result with
    | error why => exact ih h.exit ((h.unchanged db).mpr rep)
    | ok r =>
      obtain ⟨next, step, represented⟩ := h.simulate db rep
      obtain ⟨exit, final, trace, last⟩ := ih h.exit represented
      exact ⟨exit, final, .cons step trace, last⟩

theorem patch_frame {owns : Bytes → Query → Nat → Prop} {q : Query}
    {image : File.Image} {patch : File.PagePatch} {out : Bytes}
    (applied : patch.apply? image = some out)
    (owned : ∀ i, let start := patch.start image.header.pageSize
      start ≤ i ∧ i < start + patch.expected.length → owns image.source q i) :
    ByteFrame owns image.source q out := by
  have effect := File.PagePatch.apply?_effect applied
  refine ⟨effect.length, fun i outside => ?_⟩
  rw [effect.byte i]
  exact ite_eq_right (fun inside => outside (owned i inside))

theorem abort_reopen {p : Policy Edit} {pre post : Bytes} {q : Edit} {why : Refusal Error}
    (abort : DefiniteAbort p sample pre q why post) :
    TableLeaf.open? post = TableLeaf.open? pre := by
  obtain ⟨db, rep⟩ := abort.represented
  exact Eq.trans ((abort.unchanged db).mpr rep) (Eq.symm rep)

private theorem lookup_replace (rows : List Row) (id value : Int64) (key : Int)
    (present : key = id.toInt → id ∈ rows.map Row.id) :
    BTree.Abstract.lookupList key ((rows.map (replace id value)).map Row.entry) =
      if key = id.toInt then some [.integer id, .integer value]
      else BTree.Abstract.lookupList key (rows.map Row.entry) := by
  induction rows with
  | nil =>
    have ne : key ≠ id.toInt := fun h => by simpa using present h
    simp [ne, BTree.Abstract.lookupList]
  | cons row rest ih =>
    simp only [List.map_cons, Row.entry, replace_id, BTree.Abstract.lookupList]
    by_cases hit : row.id.toInt = key
    · subst key
      by_cases same : row.id = id
      · simp [replace, same]
      · have ne : row.id.toInt ≠ id.toInt := fun h => same (Int64.toInt.inj h)
        simp [replace, same, ne]
    · rw [ite_eq_right hit, ite_eq_right hit]
      apply ih
      intro eq
      have ne : id ≠ row.id := fun h => hit (by rw [← h, eq])
      simpa [ne] using present eq

theorem update_read {p : Policy Edit} {pre post : Bytes} {db : Snapshot}
    {id value : Int64} {count : Nat}
    (rep : sample.represents pre db) (present : db.has id)
    (success : Success p sample pre (.update (.integer id) (.integer value)) count post) :
    count = 1 ∧ ∀ key, readRow post key =
      if key = id.toInt then some (some [.integer id, .integer value]) else readRow pre key := by
  obtain ⟨next, step, opened⟩ := success.simulate db rep
  dsimp only [Model.Step, sample] at step
  cases applied : db.apply (.update (.integer id) (.integer value)) with
  | error e => rw [applied] at step; contradiction
  | ok edit =>
    rw [applied] at step
    cases step
    obtain ⟨rows, changed⟩ := update_rows db applied
    rw [ite_eq_left present] at rows changed
    have ordered : edit.snapshot.orderedRows = db.orderedRows.map (replace id value) := by
      unfold Snapshot.orderedRows
      rw [rows]
      exact (List.map_mergeSort (fun a _ b _ => by simp only [replace_id])).symm
    have member : id ∈ db.orderedRows.map Row.id :=
      ((List.mergeSort_perm db.rows _).map Row.id).mem_iff.mpr present
    refine ⟨changed, fun key => ?_⟩
    change TableLeaf.open? pre = some db.readTable at rep
    change TableLeaf.open? post = some edit.snapshot.readTable at opened
    simp only [readRow, rep, opened, Option.map_some, Snapshot.readTable,
      BTree.Query.ReadModel.ofList, ordered, lookup_replace _ id value key (fun _ => member)]
    split <;> rfl

end Silmaril.Proofs.Formats.Sqlite.AtomicWrite
