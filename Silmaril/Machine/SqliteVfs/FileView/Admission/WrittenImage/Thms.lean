module

public import Silmaril.Formats.Sqlite.File.WriteProfile.Defs
public import Silmaril.Machine.SqliteVfs.FileView.Admission.Frontend.Defs
public import Silmaril.Machine.SqliteVfs.PageRead.Defs
import Silmaril.Proofs.Machine.SqliteVfs.FileView.Admission.WrittenImage.Readback

public section

namespace Silmaril.Machine.SqliteVfs.FileView.Admission.WrittenImage

open Silmaril.Formats.Sqlite
open Silmaril.Formats.Sqlite.WriteProfile (Snapshot)
open Silmaril.Formats.Sqlite.WriteProfile.Image
open Silmaril.Machine.SqliteVfs
open Silmaril.Machine.SqliteVfs.PageRead
open Silmaril.Machine.SqliteVfs.FileView.Admission.Frontend (QueryError query executeQuery)

/-- A successful raw image encoding supplies the exact catalogue and table
buffers to two owned read-only fills on that image. -/
theorem encoded_image_fills (capacity : Nat) (file : FileState) (cache : Cache)
    (handle : Handle) (catalogueSlot tableSlot : SlotId)
    {snapshot : Snapshot} {source : Silmaril.Formats.Bytes}
    (encoded : encode snapshot = .ok source) (same : file.bytes = source.toList)
    (live : (file.mode handle).isNone = false)
    (catalogueOwned : cache catalogueSlot = some .vacant)
    (tableOwned : cache tableSlot = some .vacant) (distinct : tableSlot ≠ catalogueSlot) :
    ∃ catalogue table,
      cataloguePage = .ok catalogue ∧ tablePage snapshot = .ok table ∧
      let cataloguePage : Page := ⟨handle, 1, 512⟩
      let tablePage : Page := ⟨handle, 2, 512⟩
      let catalogueRead : Exchange := ⟨cataloguePage.request, .ok catalogue⟩
      let tableRead : Exchange := ⟨tablePage.request, .ok table⟩
      let first := fill (readOnly capacity) file cache catalogueSlot cataloguePage
      let second := fill (readOnly capacity) first.file first.cache tableSlot tablePage
      first = ⟨.ok catalogue, file, cache.install catalogueSlot cataloguePage catalogue, [catalogueRead]⟩ ∧
        second = ⟨.ok table, file,
          (cache.install catalogueSlot cataloguePage catalogue).install tableSlot tablePage table,
          [tableRead]⟩ ∧
        Trace.Valid (readOnly capacity) file [catalogueRead, tableRead] file :=
  Silmaril.Proofs.Machine.SqliteVfs.FileView.Admission.WrittenImage.encoded_image_fills capacity file cache handle catalogueSlot tableSlot
    encoded same live catalogueOwned tableOwned distinct

/-- A serialized snapshot read through two owned slots supplies its logical
table to both the VDBE and the restricted frontend with their exact outcomes. -/
theorem encoded_image_fill_query (capacity : Nat) (file : FileState) (cache : Cache)
    (handle : Handle) (catalogueSlot tableSlot : SlotId)
    {snapshot : Snapshot} {source : Silmaril.Formats.Bytes}
    (encoded : encode snapshot = .ok source) (same : file.bytes = source.toList)
    (live : (file.mode handle).isNone = false)
    (catalogueOwned : cache catalogueSlot = some .vacant)
    (tableOwned : cache tableSlot = some .vacant) (distinct : tableSlot ≠ catalogueSlot) :
    let catalogue : Page := ⟨handle, 1, 512⟩
    let table : Page := ⟨handle, 2, 512⟩
    let first := fill (readOnly capacity) file cache catalogueSlot catalogue
    let second := fill (readOnly capacity) first.file first.cache tableSlot table
    ∃ tableBytes, second.result = .ok tableBytes ∧
      Trace.Valid (readOnly capacity) file (first.trace ++ second.trace) second.file ∧
      let view := File.View.ofBytes (Silmaril.Formats.Bytes.ofList tableBytes)
      FileView.VdbeLeaf.table? view 0 = some snapshot.readTable ∧
      (∀ sql, query view 0 sql = match Shell.parse? sql with
        | none => .error .unsupportedSql
        | some parsed => executeQuery snapshot.readTable parsed) ∧
      ∀ db root program fuel initial,
        FileView.VdbeLeaf.run? view 0 db root program fuel initial =
          some (Vdbe.run (FileView.VdbeLeaf.database snapshot.readTable db root) program fuel initial) :=
  Silmaril.Proofs.Machine.SqliteVfs.FileView.Admission.WrittenImage.encoded_image_fill_query capacity file cache handle catalogueSlot tableSlot
    encoded same live catalogueOwned tableOwned distinct

end Silmaril.Machine.SqliteVfs.FileView.Admission.WrittenImage
