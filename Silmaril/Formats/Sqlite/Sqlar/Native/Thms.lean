module

public import Silmaril.Formats.Sqlite.Sqlar.Native.Image
import Silmaril.Proofs.Formats.Sqlite.Sqlar.Native.Read
import Silmaril.Formats.Sqlite.Sqlar.Thms

public section
namespace Silmaril.Formats.Sqlite.Sqlar.Native

open Integrity.Ownership (Frame Claims)

theorem row_columns {slots : Slots} {r : Row} (h : row? slots = some r) :
    columns r = slots :=
  Proofs.Formats.Sqlite.Sqlar.Native.row_columns h

theorem row_inverse (m : Member) (bound : m.row.sz.toNat ≤ 16777216) :
    row? (columns m.row) = some m.row :=
  Proofs.Formats.Sqlite.Sqlar.Native.row_inverse m bound

theorem member_columns {slots : Slots} {fuel : Nat} {m : Member}
    (h : member? slots fuel = some m) : columns m.row = slots :=
  Proofs.Formats.Sqlite.Sqlar.Native.member_columns h

theorem project_sound {rows : List Slots} {a : Archive} (h : project? rows = some a) :
    Tree a ∧ (projection a).Perm rows :=
  Proofs.Formats.Sqlite.Sqlar.Native.project_sound h

theorem project_sorted {rows : List Slots} {a : Archive} (h : project? rows = some a) :
    a.Pairwise (fun m n => byName m n = true) :=
  Proofs.Formats.Sqlite.Sqlar.Native.project_sorted h

theorem scanRows_iff (maxRows : Nat) (image : File.Image) (root : Nat) (b : Batch) :
    scanRows? maxRows image root = some b ↔ ScannedRows maxRows image root b :=
  Proofs.Formats.Sqlite.Sqlar.Native.scanRows_iff maxRows image root b

theorem scan_iff (image : File.Image) (root : Nat) (b : Batch) :
    scan? image root = some b ↔ Scanned image root b :=
  Proofs.Formats.Sqlite.Sqlar.Native.scan_iff image root b

theorem catalog_selected {rows : List Slots} {cat : Catalog} (h : catalog? rows = some cat) :
    ∃ objects, rows.mapM object? = some objects ∧
      cat.table ∈ objects ∧ cat.table.type = "table" ∧ cat.table.name = "sqlar" ∧
      schemaOK cat.table.sql ∧ cat.index ∈ objects ∧
      cat.index.name = "sqlite_autoindex_sqlar_1" ∧ cat.index.tableName = "sqlar" :=
  Proofs.Formats.Sqlite.Sqlar.Native.catalog_selected h

theorem separated_page {f : Frame} {cs : Claims} (h : separated f cs)
    {page : Nat} (hp : page ∈ cs.pages) :
    f.InBounds page ∧ ¬ f.Reserved page ∧ cs.pages.count page = 1 :=
  Proofs.Formats.Sqlite.Sqlar.Native.separated_page h hp

theorem readWithCatalogLimit_iff (maxObjects : Nat) (bytes : Bytes) (a : Archive) :
    readWithCatalogLimit? maxObjects bytes = some a ↔
      ∃ rows, SourceWithCatalogLimit maxObjects bytes rows ∧ project? rows = some a :=
  Proofs.Formats.Sqlite.Sqlar.Native.readWithCatalogLimit_iff maxObjects bytes a

theorem readWithCatalogLimit_mono {lo hi : Nat} {bytes : Bytes} {a : Archive}
    (le : lo ≤ hi) (h : readWithCatalogLimit? lo bytes = some a) :
    readWithCatalogLimit? hi bytes = some a :=
  Proofs.Formats.Sqlite.Sqlar.Native.readWithCatalogLimit_mono le h

theorem read_of_source {bytes : Bytes} {rows : List Slots} (h : Source bytes rows) :
    read? bytes = project? rows :=
  Proofs.Formats.Sqlite.Sqlar.Native.readWithCatalogLimit_of_source h

theorem read_iff (bytes : Bytes) (a : Archive) :
    read? bytes = some a ↔ ∃ rows, Source bytes rows ∧ project? rows = some a :=
  readWithCatalogLimit_iff defaultCatalogLimit bytes a

theorem member_roundtrip (m : Member) (hs : m.row.sz.toNat ≤ 16777216)
    (hc : usePacked m → storedSize m ≤ 16384) :
    member? (columns m.row) 16777216 = some m :=
  Proofs.Formats.Sqlite.Sqlar.Native.member_complete (row_inverse m hs) hs hc

/-- Physical scan order may differ from binary name order. Every record,
including its stored bytes, occurs with the same multiplicity. -/
theorem read_projection {bytes : Bytes} {rows : List Slots} {a : Archive}
    (src : Source bytes rows) (h : read? bytes = some a) :
    Tree a ∧ (projection a).Perm rows ∧ a.Pairwise (fun m n => byName m n = true) := by
  rw [read_of_source src] at h
  exact ⟨(project_sound h).1, (project_sound h).2, project_sorted h⟩

/-- Changes to other tables are immaterial if both images satisfy the
physical preconditions and expose the same SQLAR slots in cursor order. -/
theorem same_rows {x y : Bytes} {rows : List Slots} (hx : Source x rows) (hy : Source y rows) :
    read? x = read? y :=
  (read_of_source hx).trans (read_of_source hy).symm

theorem native_listing {bytes : Bytes} {rows : List Slots} {a : Archive} {q : Request} {p : Plan}
    (src : Source bytes rows) (read : read? bytes = some a)
    (op : q.op = .list) (planned : plan q a [] = .ok p) :
    (projection a).Perm rows ∧ p.edit = {} ∧ p.write = [] ∧
      p.lines = (a.filter (selected q)).map (listing q) :=
  ⟨(read_projection src read).2.1, list_observation planned op⟩

end Silmaril.Formats.Sqlite.Sqlar.Native
