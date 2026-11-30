module

import Silmaril.Machine.SqliteVfs.FileView.Admission.WrittenImage.Thms
meta import Silmaril.Formats.Sqlite.File.WriteProfile.Defs
meta import Silmaril.Machine.SqliteVfs.FileView.Admission.Frontend.Defs
meta import Silmaril.Machine.SqliteVfs.PageRead.Defs

namespace Silmaril.Machine.SqliteVfs.FileView.Admission.WrittenImage

open Silmaril.Formats.Sqlite
open Silmaril.Formats.Sqlite.WriteProfile (Snapshot)
open Silmaril.Formats.Sqlite.WriteProfile.Image
open Silmaril.Machine.SqliteVfs
open Silmaril.Machine.SqliteVfs.PageRead
open Silmaril.Machine.SqliteVfs.FileView.Admission.Frontend (query)

private def signedRows : Snapshot :=
  ⟨[⟨128, -129⟩, ⟨-9223372036854775808, 17⟩, ⟨9223372036854775807, -8⟩], by decide⟩

private def exactRead (handle : Handle) (offset : Int) (bytes : Bytes) : Trace → Bool
  | [⟨.read actualHandle actualOffset 512, .ok reply⟩] =>
    actualHandle == handle && actualOffset == offset && reply == bytes
  | _ => false

private def check (snapshot : Snapshot) (expected : List (List Int)) : Bool := Id.run do
  let .ok source := encode snapshot | return false
  let .ok catalogueBytes := cataloguePage | return false
  let .ok tableBytes := tablePage snapshot | return false
  let file : FileState := ⟨source.toList, some .readOnly, 4⟩
  let cache : Cache := fun slot => if slot < 2 then some .vacant else none
  let catalogue : Page := ⟨⟨4⟩, 1, 512⟩
  let table : Page := ⟨⟨4⟩, 2, 512⟩
  let first := fill (readOnly source.length) file cache 0 catalogue
  let second := fill (readOnly source.length) first.file first.cache 1 table
  let .ok bytes := second.result | return false
  let view := File.View.ofBytes (Silmaril.Formats.Bytes.ofList bytes)
  let .ok result := query view 0 "SELECT amount,id FROM sample ORDER BY id DESC LIMIT 2"
    | return false
  let .error .unsupportedSql := query view 0 "SELECT count(*) FROM sample" | return false
  return exactRead catalogue.handle 0 catalogueBytes first.trace &&
    exactRead table.handle 512 tableBytes second.trace &&
    bytes == tableBytes && second.file == file &&
    second.cache 0 == some (.resident catalogue catalogueBytes) &&
    second.cache 1 == some (.resident table tableBytes) && second.cache 2 == none &&
    result.columns == ["amount", "id"] && result.rows == expected

#guard check Snapshot.empty []
#guard check signedRows [[-8, 9223372036854775807], [-129, 128]]

#print axioms encoded_image_fills
#print axioms encoded_image_fill_query

end Silmaril.Machine.SqliteVfs.FileView.Admission.WrittenImage
