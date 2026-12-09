module

public import Silmaril.Formats.Sqlite.Sql.Keywords.Defs

/-! Kernel-checked examples for the SQLite keyword declaration. -/

namespace Silmaril.Formats.Sqlite.Sql.Keywords.Tests

open Silmaril.Data.Keyword
open Silmaril.Formats.Sqlite.Sql.Keywords

example : sqlite.support.keys.length = 147 := by decide +kernel
example : sqlite.support.keys.Nodup := sqlite.support.nodup
example : sqlite.support.keys.Pairwise (fun a b => byteLexLt a b = true) := sqlite.support.sorted

/-- Actual SQLite keywords are recognized exactly, independent of ASCII case. -/
example : sqlite.recognizesString "SELECT" = true := by decide +kernel
example : sqlite.recognizesString "select" = true := by decide +kernel
example : sqlite.recognizesString "SeLeCt" = true := by decide +kernel
example : sqlite.recognizesString "WITHOUT" = true := by decide +kernel

/-- Invalid and extended spellings are not exact-token matches. -/
example : sqlite.recognizesString "" = false := by decide +kernel
example : sqlite.recognizesString "selectx" = false := by decide +kernel
example : sqlite.recognizesString "select " = false := by decide +kernel

/-- Prefix classification is explicit and separate from exact recognition. -/
example : sqlite.classifyString "sel" = .class .properPrefix := by decide +kernel
example : sqlite.recognizesString "sel" = false := by decide +kernel
example : sqlite.classifyString "select" = .class .exact := by decide +kernel
example : sqlite.classifyString "is" = .class .exactAndProperPrefix := by decide +kernel
example : sqlite.classifyString "selectx" = .class .none := by decide +kernel

/-- ASCII-insensitive mode rejects non-ASCII rather than normalizing Unicode. -/
example : sqlite.recognizesString "sélect" = false := by decide +kernel
example : sqlite.classifyString "sélect" = .invalid := by decide +kernel
example : sqlite.classifyBytes [0xff] = .invalid := by decide +kernel

/-- String and raw UTF-8 byte-array recognition agree at the boundary. -/
example : sqlite.recognizesByteArray "SELECT".toUTF8 = sqlite.recognizesString "SELECT" := by rfl
example : sqlite.recognizesBytes (stringBytes "WITH") = sqlite.recognizesString "WITH" := by rfl

end Silmaril.Formats.Sqlite.Sql.Keywords.Tests
