module

import Silmaril.Formats.Sqlite.File.Verdict.Thms
meta import Silmaril.Formats.Sqlite.File.Verdict.Defs

/-! Synthetic one-page files, each changing one header field of a valid
512-byte database, and their verdicts. -/

namespace Silmaril.Formats.Sqlite.File

/-- A valid one-page database: page size 512, page count 1, schema format 4,
UTF-8, change counter equal to the version-valid-for number. -/
private def base : List UInt8 :=
  [83, 81, 76, 105, 116, 101, 32, 102, 111, 114, 109, 97, 116, 32, 51, 0,
    2, 0, 1, 1, 0, 64, 32, 32,
    0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 1, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] ++
  List.replicate 20 0 ++ [0, 0, 0, 1, 0, 0, 0, 0] ++ List.replicate 412 0

private def setByte (bytes : List UInt8) (change : Nat × UInt8) : List UInt8 :=
  bytes.set change.1 change.2

/-- `base` with the given bytes replaced and `extra` zero bytes appended. -/
private def file (edits : List (Nat × UInt8)) (extra : Nat := 0) : Bytes :=
  ⟨⟨(edits.foldl setByte base ++ List.replicate extra 0).toArray⟩⟩

private def tag (source : Bytes) : String :=
  match verdict source with
  | .ok image => s!"ok {image.pageCount}"
  | .invalid reason => s!"invalid {repr reason}"
  | .unsupported reason => s!"unsupported {repr reason}"

#guard tag (file []) = "ok 1"
#guard tag (file [(31, 2)] 512) = "ok 2"

-- Conditions under which a cited stock check rejects the file.
#guard tag (file [(0, 0)]) = "invalid Silmaril.Formats.Sqlite.File.Invalid.magic"
#guard tag (file [(16, 3)]) = "invalid Silmaril.Formats.Sqlite.File.Invalid.pageSize"
#guard tag (file [(19, 3)]) = "invalid Silmaril.Formats.Sqlite.File.Invalid.readVersion"
#guard tag (file [(20, 40)]) = "invalid Silmaril.Formats.Sqlite.File.Invalid.usableSize"
#guard tag (file [(21, 65)]) = "invalid Silmaril.Formats.Sqlite.File.Invalid.payloadFractions"
#guard tag (file [(47, 5)]) = "invalid Silmaril.Formats.Sqlite.File.Invalid.schemaFormat"
#guard tag (file [(31, 2)]) = "invalid Silmaril.Formats.Sqlite.File.Invalid.pageCount"
#guard tag (file [(35, 2)]) = "invalid Silmaril.Formats.Sqlite.File.Invalid.freelistTrunk"
#guard tag (file [(39, 2)]) = "invalid Silmaril.Formats.Sqlite.File.Invalid.freelistCount"
#guard tag (file [(55, 2)]) = "invalid Silmaril.Formats.Sqlite.File.Invalid.largestRoot"
#guard tag (file [(67, 1)]) = "invalid Silmaril.Formats.Sqlite.File.Invalid.incrementalVacuum"

-- An unauthoritative header page count is not checked against the file.
#guard tag (file [(31, 2), (27, 2)]) = "ok 1"

-- Invalid takes precedence over unsupported.
#guard tag (file [(0, 0), (18, 0)]) = "invalid Silmaril.Formats.Sqlite.File.Invalid.magic"

-- Conditions under which this reader declines a file that stock does not reject.
#guard tag (file [(18, 0)]) = "unsupported Silmaril.Formats.Sqlite.File.Unsupported.writeVersion"
#guard tag (file [(19, 0)]) = "unsupported Silmaril.Formats.Sqlite.File.Unsupported.readVersion"
#guard tag (file [(80, 1)]) = "unsupported Silmaril.Formats.Sqlite.File.Unsupported.reservedZone"
#guard tag (file [(59, 4)]) = "unsupported Silmaril.Formats.Sqlite.File.Unsupported.encoding"
#guard tag (file [(59, 0)]) =
  "unsupported Silmaril.Formats.Sqlite.File.Unsupported.unspecifiedEncoding"
#guard tag (file [(46, 1), (47, 4)]) =
  "unsupported Silmaril.Formats.Sqlite.File.Unsupported.schemaFormat"
#guard tag (file [] 7) = "unsupported Silmaril.Formats.Sqlite.File.Unsupported.partialPage"
#guard tag ⟨⟨(base.take 50).toArray⟩⟩ =
  "unsupported Silmaril.Formats.Sqlite.File.Unsupported.short"

end Silmaril.Formats.Sqlite.File
