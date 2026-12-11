module

public import Silmaril.Formats.Sqlite.BTree.Query.Assembly.Thms
public import Silmaril.Formats.Sqlite.Integrity.WholeImage.Defs
import Silmaril.Formats.Sqlite.Integrity.Physical.Thms

public section
namespace Silmaril.Proofs.Formats.Sqlite.BTree.Query.Ordered

open Silmaril.Formats.Sqlite Silmaril.Formats.Sqlite.BTree
open Silmaril.Formats.Sqlite.BTree.Query

private def key : Wire.Tree.Entry → Option Integrity.Tree.Entry
  | .tableRow id _ => some (.row id.toInt)
  | .tableSeparator id => some (.separator id.toInt)
  | .indexRecord _ => none

private theorem subkeys {encoding : File.TextEncoding} {entries : List Wire.Tree.Entry}
    {rows : List (Int × List Value)} (h : tableEntries? encoding entries = some rows) :
    (rows.map fun r => Integrity.Tree.Entry.row r.1).Sublist (entries.filterMap key) := by
  induction entries generalizing rows with
  | nil => cases h; simp
  | cons entry rest ih =>
    cases entry with
    | indexRecord _ => cases h
    | tableSeparator id => exact (ih h).cons (.separator id.toInt)
    | tableRow id payload =>
      obtain ⟨row, _, tail⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨rs, parsed, eq⟩ := Option.bind_eq_some_iff.mp tail
      cases eq
      exact (ih parsed).cons_cons (.row id.toInt)

local instance : Trans Integrity.Tree.Entry.Step Integrity.Tree.Entry.Step Integrity.Tree.Entry.Step where
  trans {a b c} h k := by
    cases a <;> cases b <;> cases c <;>
      simp only [Integrity.Tree.Entry.Step, Integrity.Tree.Entry.key] at * <;> omega

theorem strict {encoding : File.TextEncoding} {entries : List Wire.Tree.Entry}
    {rows : List (Int × List Value)} (order : Integrity.WholeImage.rowidOrder entries = true)
    (decoded : tableEntries? encoding entries = some rows) :
    rows.Pairwise (fun a b => a.1 < b.1) := by
  simp only [Integrity.WholeImage.rowidOrder, Bool.and_eq_true, Integrity.adjacentOk_iff,
    decide_eq_true_eq] at order
  have pairs : (entries.filterMap key ++ [Integrity.Tree.Entry.separator Integrity.Tree.largestInt64]).Pairwise
      Integrity.Tree.Entry.Step := List.isChain_iff_pairwise.mp order.2
  have p := List.Pairwise.sublist (subkeys decoded) (List.pairwise_append.mp pairs).1
  have lifted := List.pairwise_map.mp p
  exact lifted

theorem cells {a : Wire.Tree.Assembly} {cs : List Integrity.Cell}
    (h : Integrity.WholeImage.tableCells? a = some cs) :
    a.family = .table ∧ ∃ rows, tableEntries? .utf8 a.entries = some rows ∧
      cs.mapM (fun c => c.rowid.map (fun id => (id.toInt, c.record))) = some rows := by
  unfold Integrity.WholeImage.tableCells? at h
  obtain ⟨_, family, h⟩ := Option.bind_eq_some_iff.mp h
  have table : a.family = .table := by
    by_contra bad
    simp [guard, bad, failure] at family
  refine ⟨table, ?_⟩
  obtain ⟨groups, read, eq⟩ := Option.bind_eq_some_iff.mp h
  cases eq
  clear * - read
  generalize a.entries = es at read ⊢
  induction es generalizing groups with
  | nil => cases read; exact ⟨[], rfl, rfl⟩
  | cons entry rest ih =>
    rw [List.mapM_cons] at read
    obtain ⟨group, decoded, next⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨gs, tail, eq⟩ := Option.bind_eq_some_iff.mp next
    cases eq
    obtain ⟨rows, vals, cells⟩ := ih gs tail
    cases entry with
    | indexRecord _ => cases decoded
    | tableSeparator id =>
      cases decoded
      exact ⟨rows, vals, cells⟩
    | tableRow id bytes =>
      obtain ⟨fields, parsed, eq⟩ := Option.bind_eq_some_iff.mp decoded
      cases eq
      refine ⟨(id.toInt, fields.toList) :: rows, ?_, ?_⟩
      · simp [tableEntries?, storageRow?, parsed, vals]
      · simp only [List.flatten_cons, List.singleton_append, List.mapM_cons, cells]
        simp [Integrity.Cell.record]

theorem represents {image limits} (t : Integrity.WholeImage.ReadTree image limits)
    (utf8 : image.header.encoding = .utf8) {cs : List Integrity.Cell}
    (h : Integrity.WholeImage.tableCells? t.assembly = some cs) :
    ∃ tree, RepresentsTable image.header.encoding t.assembly tree ∧
      cs.mapM (fun c => c.rowid.map (fun id => (id.toInt, c.record))) = some tree.entries := by
  obtain ⟨family, rows, decoded, aligned⟩ := cells h
  have layout := t.layout
  simp only [Integrity.WholeImage.layoutOk, family, Bool.and_eq_true] at layout
  obtain ⟨tree, rep⟩ := representsTable_exists family decoded (strict layout.2 decoded)
  rw [utf8]
  exact ⟨tree, rep, aligned.trans (decoded.symm.trans rep.2.2)⟩

end Silmaril.Proofs.Formats.Sqlite.BTree.Query.Ordered
