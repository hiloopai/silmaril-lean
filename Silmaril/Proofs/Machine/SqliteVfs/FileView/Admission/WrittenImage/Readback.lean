module

public import Silmaril.Formats.Sqlite.File.WriteProfile.Defs
public import Silmaril.Machine.SqliteVfs.FileView.Admission.Frontend.Defs
public import Silmaril.Machine.SqliteVfs.PageRead.Defs
import Silmaril.Formats.Sqlite.File.Thms
import Silmaril.Formats.Sqlite.File.View.Materialize.Thms
import Silmaril.Formats.Sqlite.File.WriteProfile.Parse.Thms
import Silmaril.Formats.Sqlite.File.WriteProfile.TablePage.Scan.Thms
import Silmaril.Machine.SqliteVfs.FileView.Admission.Thms
import Silmaril.Machine.SqliteVfs.PageRead.Thms

public section

namespace Silmaril.Proofs.Machine.SqliteVfs.FileView.Admission.WrittenImage

open Silmaril.Formats.Sqlite
open Silmaril.Formats.Sqlite.WriteProfile (Snapshot)
open Silmaril.Formats.Sqlite.WriteProfile.Image
open Silmaril.Machine.SqliteVfs
open Silmaril.Machine.SqliteVfs.PageRead
open Silmaril.Machine.SqliteVfs.FileView.Admission.Frontend (QueryError query executeQuery)

private theorem fill_serialized_page (capacity : Nat) (file : FileState) (image : File.Image)
    (number : Nat) (view : File.View) (handle : Handle) (cache : Cache) (slot : SlotId)
    {source : Silmaril.Formats.Bytes} (parsed : File.parse? source = some image)
    (same : file.bytes = image.source.toList) (found : image.page? number = some view)
    (live : (file.mode handle).isNone = false) (owned : cache slot = some .vacant)
    (bytes : List UInt8) (materialized : view.materialize = Silmaril.Formats.Bytes.ofList bytes) :
    let page : Page := ⟨handle, number, image.header.pageSize⟩
    fill (readOnly capacity) file cache slot page =
      ⟨.ok bytes, file, cache.install slot page bytes, [⟨page.request, .ok bytes⟩]⟩ := by
  obtain ⟨buffer, filled, length, pointwise⟩ :=
    FileView.Admission.parsed_image_page_fill capacity file image number view handle cache slot
      parsed same found live owned
  have compare := (view.ofList_eq_materialize buffer length pointwise).trans materialized
  have bufferEq : buffer = bytes := by
    simpa using congrArg Silmaril.Formats.Bytes.toList compare
  rwa [bufferEq] at filled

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
        Trace.Valid (readOnly capacity) file [catalogueRead, tableRead] file := by
  obtain ⟨image, parsed, catalogue, table, catalogueEncoded, tableEncoded, first, second,
    firstFound, firstSource, _, firstLength, firstBytes, secondFound, _, _, _, secondBytes⟩ :=
    encode_pages encoded
  have firstView := File.Image.page?_spec image 1 first firstFound
  have imageBytes : file.bytes = image.source.toList := by
    rw [← firstView.2.2.1, firstSource]
    exact same
  have pageSize : image.header.pageSize = 512 := firstView.2.2.2.2.symm.trans firstLength
  let firstPage : Page := ⟨handle, 1, 512⟩
  let secondPage : Page := ⟨handle, 2, 512⟩
  have firstFill := fill_serialized_page capacity file image 1 first handle cache catalogueSlot
    parsed imageBytes firstFound live catalogueOwned catalogue firstBytes
  dsimp only at firstFill
  rw [pageSize] at firstFill
  have secondOwned : cache.install catalogueSlot firstPage catalogue tableSlot = some .vacant := by
    simp [Cache.install, distinct, tableOwned]
  have secondFill := fill_serialized_page capacity file image 2 second handle
    (cache.install catalogueSlot firstPage catalogue) tableSlot parsed imageBytes secondFound
    live secondOwned table secondBytes
  dsimp only at secondFill
  rw [pageSize] at secondFill
  have firstValid := fill_trace (readOnly capacity) file cache catalogueSlot firstPage
  have secondValid := fill_trace (readOnly capacity) file
    (cache.install catalogueSlot firstPage catalogue) tableSlot secondPage
  dsimp only at firstValid secondValid
  change fill (readOnly capacity) file cache catalogueSlot firstPage = _ at firstFill
  change fill (readOnly capacity) file
    (cache.install catalogueSlot firstPage catalogue) tableSlot secondPage = _ at secondFill
  rw [firstFill] at firstValid
  rw [secondFill] at secondValid
  refine ⟨catalogue, table, catalogueEncoded, tableEncoded, firstFill, ?_, ?_⟩
  · change fill (readOnly capacity)
      (fill (readOnly capacity) file cache catalogueSlot firstPage).file
      (fill (readOnly capacity) file cache catalogueSlot firstPage).cache tableSlot secondPage = _
    rw [firstFill]
    exact secondFill
  · cases firstValid with
    | cons step tail =>
      cases tail
      exact .cons step secondValid

private theorem emitted_table {snapshot : Snapshot} {bytes : Silmaril.Machine.SqliteVfs.Bytes}
    (emitted : tablePage snapshot = .ok bytes) :
    FileView.VdbeLeaf.table? (File.View.ofBytes (Silmaril.Formats.Bytes.ofList bytes)) 0 =
      some snapshot.readTable := by
  have rows := tablePage_read_rows emitted
  cases decoded : TableLeaf.read? (File.View.ofBytes (Silmaril.Formats.Bytes.ofList bytes)) 0 with
  | none => simp [decoded] at rows
  | some cells =>
    have accepted : cells.mapM TableLeaf.row? = some (snapshot.orderedRows.map
        Silmaril.Formats.Sqlite.WriteProfile.Row.entry) := by simpa [decoded] using rows
    simp [FileView.VdbeLeaf.table?, decoded, accepted, Snapshot.readTable]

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
          some (Vdbe.run (FileView.VdbeLeaf.database snapshot.readTable db root) program fuel initial) := by
  obtain ⟨catalogueBytes, tableBytes, _, emitted, first, second, valid⟩ :=
    encoded_image_fills capacity file cache handle catalogueSlot tableSlot
      encoded same live catalogueOwned tableOwned distinct
  dsimp only at first second ⊢
  have table := emitted_table emitted
  refine ⟨tableBytes, congrArg Outcome.result second, ?_, table, ?_, ?_⟩
  · rw [congrArg Outcome.trace first, congrArg Outcome.trace second, congrArg Outcome.file second]
    exact valid
  · intro sql
    cases parsed : Shell.parse? sql <;> simp [query, table, parsed]
  · intro db root program fuel initial
    simp [FileView.VdbeLeaf.run?, table]

end Silmaril.Proofs.Machine.SqliteVfs.FileView.Admission.WrittenImage
