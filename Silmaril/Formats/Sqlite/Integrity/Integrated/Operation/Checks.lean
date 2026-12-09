module

import Silmaril.Formats.Sqlite.Integrity.Integrated.Operation.Thms

/-! Synthetic byte-snapshot smoke checks for the integrated operation bridge. -/
namespace Silmaril.Formats.Sqlite.Integrity.Integrated.Operation

open Silmaril.Formats Silmaril.Formats.Sqlite Silmaril.Formats.Sqlite.Integrity
open Silmaril.Formats.Sqlite.File.Operation (ByteSnapshot)

private def emptySnapshot : ByteSnapshot := ⟨Bytes.ofList []⟩

private def noSql : Interpretation := fun _ => none

example : report .quick noSql emptySnapshot = .unsupported .header := by decide +kernel

example : observe noSql emptySnapshot = .unsupported .header := by decide +kernel

example : verifyRebuild noSql emptySnapshot emptySnapshot = .unsupported .header := rfl

end Silmaril.Formats.Sqlite.Integrity.Integrated.Operation
