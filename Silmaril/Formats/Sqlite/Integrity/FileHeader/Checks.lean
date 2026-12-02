module

import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Sqlite.Integrity.FileHeader.Thms
import Silmaril.Formats.Sqlite.Integrity.Decoder.Defs
import Silmaril.Formats.Sqlite.Integrity.Fixtures.Defs
meta import Silmaril.Data.IncludeBytes
meta import Silmaril.Formats.Sqlite.Integrity.FileHeader.Defs
meta import Silmaril.Formats.Sqlite.Integrity.Decoder.Defs
meta import Silmaril.Formats.Sqlite.Integrity.Fixtures.Defs
meta import Silmaril.Formats.Sqlite.File.Verdict.Defs

/-! Both header readers on the stock-written fixture databases of
`Integrity/Fixtures/data`, and on edits that Integrity passes but
`File.verdict` declines. -/

namespace Silmaril.Formats.Sqlite.Integrity.FileHeader

open Silmaril.Formats Silmaril.Formats.Sqlite Silmaril.Formats.Sqlite.Integrity

private def valid : Bytes := ⟨include_bytes "../Fixtures/data/valid.db"⟩
private def foreignKey : Bytes := ⟨include_bytes "../Fixtures/data/foreign-key.db"⟩
private def text : Bytes := ⟨include_bytes "../Fixtures/data/text.db"⟩
private def rawText : Bytes := ⟨include_bytes "../Fixtures/data/raw-text.db"⟩
private def integerText : Bytes := ⟨include_bytes "../Fixtures/data/integer-text.db"⟩
private def multiPage : Bytes := ⟨include_bytes "../Fixtures/data/multi-page.db"⟩

private def run (profile : Profile) (policy : Policy) (file : Bytes) : FileVerdict :=
  checkFile decode? profile policy Fixtures.interp file

private def setByte (file : Bytes) (offset : Nat) (byte : UInt8) : Bytes :=
  ⟨file.data.set! offset byte⟩

private def appendZeros (file : Bytes) (count : Nat) : Bytes :=
  ⟨file.data ++ ⟨Array.replicate count 0⟩⟩

/-- Both readers accept the file, agree on its header, and count the same
pages. -/
private def agree (file : Bytes) : Bool :=
  match decodeHeader? file, File.parse? file with
  | some raw, some image => decide (raw.Agrees image.header) && image.pageCount == raw.pageCount
  | _, _ => false

private def tag (file : Bytes) : String :=
  match File.verdict file with
  | .ok image => s!"ok {image.pageCount}"
  | .invalid reason => s!"invalid {repr reason}"
  | .unsupported reason => s!"unsupported {repr reason}"

#guard [valid, foreignKey, text, rawText, integerText, multiPage].all agree

#guard [valid, foreignKey, text, rawText, integerText, multiPage].all fun file =>
  tag file == s!"ok {File.fieldD file 28 4}"

-- Integrity does not read bytes 72–91, and its default policy allows trailing bytes.
#guard run .full {} (setByte valid 80 1) == .checked .pass
#guard tag (setByte valid 80 1) =
  "unsupported Silmaril.Formats.Sqlite.File.Unsupported.reservedZone"
#guard run .full {} (appendZeros valid 7) == .checked .pass
#guard tag (appendZeros valid 7) =
  "unsupported Silmaril.Formats.Sqlite.File.Unsupported.partialPage"

end Silmaril.Formats.Sqlite.Integrity.FileHeader
