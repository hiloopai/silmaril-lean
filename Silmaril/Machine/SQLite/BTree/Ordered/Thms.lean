module

public import Silmaril.Machine.SQLite.BTree.Assembly.Thms
public import Silmaril.Formats.Sqlite.BTree.Query.Ordered.Thms
public import Silmaril.Formats.Sqlite.Integrity.WholeImage.Thms

public section
namespace Silmaril.Machine.SQLite.BTree

open Silmaril.Formats Silmaril.Formats.Sqlite
open Silmaril.Formats.Sqlite.BTree.Query Integrity.WholeImage VirtualMachine

private theorem encoding {bytes limits} (s : Snapshot bytes limits) :
    s.free.image.header.encoding = .utf8 := by
  have h := s.header
  simp only [headerOk, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.2

/-- A read tree from the same checked image supplies a single valid abstract
table for all point reads of stored columns at its root. -/
theorem pointProgram_snapshot {files : Nat → Option Bytes} {slot bytes limits}
    (file : files slot = some bytes) (s : Snapshot bytes limits)
    (t : ReadTree s.free.image limits) {cs : List Integrity.Cell}
    (read : tableCells? t.assembly = some cs) :
    ∃ tree, RepresentsTable s.free.image.header.encoding t.assembly tree ∧
      cs.mapM (fun c => c.rowid.map (fun id => (id.toInt, c.record))) = some tree.entries ∧
      ∀ (column : Nat) (key : Int64),
        pointResult (observe (run (readDatabase files limits)
          (pointProgram slot t.assembly.root column key) 6 initial)) =
        .ok ((tree.lookup? key.toInt).map fun row => row[column]?.getD .null) := by
  obtain ⟨tree, rep, aligned⟩ := representsTable_of_readTree t (encoding s) read
  exact ⟨tree, rep, aligned, pointProgram_tree file s.parsed t.read rep⟩

end Silmaril.Machine.SQLite.BTree
