module

public import Silmaril.Formats.Sqlite.Vacuum.CatalogRowid.Defs
public import Silmaril.Formats.Sqlite.Integrity.Resolved.Thms

public section
namespace Silmaril.Proofs.Formats.Sqlite.Vacuum.CatalogRowid

open Silmaril.Formats Silmaril.Formats.Sqlite
open Silmaril.Formats.Sqlite.Vacuum Silmaril.Formats.Sqlite.Vacuum.CatalogRowid

variable {source output : Bytes} {input obs : ResolvedPlan.Metadata} {limits : BTree.Wire.Tree.Limits}
variable {before : ResolvedPlan.Verified source input limits} {into? : Option String}

theorem owner (s : Profile before) (i : Integrity.Resolved.Index)
    (hi : .index i ∈ before.plan.entries) :
    s.table.row = i.owner.row ∧ s.table.cols = i.owner.cols := by
  obtain ⟨t, ht, hr, _, hc⟩ := before.plan.index_owner hi
  rw [s.entries, List.mem_cons] at ht
  rcases ht with eq | mem
  · cases eq
    exact ⟨hr, hc⟩
  · have h := s.allowed
    unfold allowedTail at h
    split at h <;> simp_all

private theorem lookup_rank {xs ys : List Int} (g : OneGap xs ys)
    (j : Nat) (hx : j < xs.length) (hy : j < ys.length) :
    List.lookup xs[j] (xs.zip ys) = some ys[j] ∧ ys[j] = (↑(j+1) : Int) := by
  rcases g with ⟨rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩ <;>
    simp only [List.length_cons, List.length_nil] at hx <;>
    rcases j with _ | _ | j <;> first | omega | exact ⟨rfl, rfl⟩

theorem at_position (c : Candidate before output obs into?) (j : Nat)
    {a b : CatalogEntry} (ha : before.db.observation.objects[j]? = some a)
    (hb : c.after.db.observation.objects[j]? = some b) :
    List.lookup a.rowid.toInt c.keyMap = some b.rowid.toInt ∧ b.rowid.toInt = (↑(j+1) : Int) ∧
      b = { a with rowid := b.rowid } := by
  have eq := congrArg (fun o : Observation => o.objects[j]?) c.preserved
  simp only [withoutKeys, List.getElem?_map, ha, hb, Option.map_some, Option.some.injEq] at eq
  have fields := congrArg (fun e : CatalogEntry => { e with rowid := b.rowid }) eq
  obtain ⟨hx, ax⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨hy, by'⟩ := List.getElem?_eq_some_iff.mp hb
  have rank := lookup_rank c.gap j (by simpa [keys] using hx) (by simpa [keys] using hy)
  simp only [keys, List.getElem_map, ax, by'] at rank
  exact ⟨rank.1, rank.2, fields⟩

end Silmaril.Proofs.Formats.Sqlite.Vacuum.CatalogRowid
