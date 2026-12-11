module

import Silmaril.Formats.Sqlite.File.PageRead.Thms
import Silmaril.Data.IncludeBytes
meta import Silmaril.Data.IncludeBytes
meta import Silmaril.Formats.Sqlite.File.PageRead.Defs

namespace Silmaril.Formats.Sqlite.File

open Silmaril.PageRead

-- Evaluate against the existing, unmodified stock SQLite rowid fixtures.
private def check (data : ByteArray) (width count : Nat) : Bool :=
  match parse? ⟨data⟩ with
  | none => false
  | some image =>
    let short := { image with pageCount := 1 }
    image.header.pageSize == width && image.pageCount == count &&
    readExact? data 0 16 == some ("SQLite format 3".toUTF8.data.toList ++ [0]) &&
    (List.range (count + 2)).all (fun p => image.pageRead p == ofByteArray width data p) &&
    (Source.pages (width + 1) image 1).isNone &&
    (short.pageRead 2).isNone && (ofByteArray width data 2).isSome

#guard check (include_bytes "../../BTree/Rowid/data/rowid-signed-overflow.db") 512 12
#guard check (include_bytes "../../BTree/Rowid/data/rowid-page4096.db") 4096 2

example : ofList 0 [1, 2] 1 = none := by decide
example : ofList 2 [1, 2] 0 = none := by decide
example : ofList 2 [1, 2, 3] 2 = none := by decide
example : readExact? ([1] : List UInt8) 9 0 = some [] := by decide
example : ofReader 2 (fun i => if i = 1 then none else some 7) 1 = none := by decide

-- A page-only consumer transports across representations without inspecting metadata.
example {α : Type} (f : PageRead → α) (xs : KBytes) (h : xs.wf = true) (n : Nat) :
    f (Source.pages n xs) = f (ofList n xs.toList) :=
  (kbytes_equivalent xs h).equiv.transport f

end Silmaril.Formats.Sqlite.File
