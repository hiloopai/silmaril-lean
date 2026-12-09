module

import Silmaril.Formats.Dasl.Json.Certificate.Elab
import Silmaril.Formats.Dasl.Json.Elab.Fixture

namespace Silmaril.Formats.Dasl.Json.Checks

example : Source.Document Example.source .json Example := Example.parsed
example : lookup Example [.key "z"] = some .null := dasl_path% Example ["z"]
example : lookup Example [.key "missing"] = none := by dasl_path Example ["missing"]
example : lookup Example [.key "a", .index 2, .key "late"] = some (.string "😀") :=
  dasl_path% Example ["a", 2, "late"]
example : lookup Example [.key "a", .index 2, .key "number"] = some (.bytes "1E+003".toUTF8) :=
  dasl_path% Example ["a", 2, "number"]
example : lookup Example [.key "a", .key "late"] = none := dasl_path% Example ["a", "late"]
example : lookup Example [.key "a", .index 3] = none := dasl_path% Example ["a", 3]
example : lookup Example [.key "empty", .key "x"] = none := dasl_path% Example ["empty", "x"]
example : lookup Example [] = some Example := dasl_path% Example []

example : Source.Document Rows.source .ndjson Rows := Rows.parsed
example : lookup Rows [.index 1, .key "n"] = some .null := dasl_path% Rows [1, "n"]
example : lookup Rows [.index 2, .index 1] = some (.bytes "-0".toUTF8) := dasl_path% Rows [2, 1]
example : lookup Rows [.index 3] = none := dasl_path% Rows [3]
example : lookup Empty [.index 0] = none := dasl_path% Empty [0]

example : lookup Edited [.key "z"] = some (.bool true) := dasl_path% Edited ["z"]
example : True := by
  fail_if_success have : lookup Edited [.key "z"] = some .null := dasl_path% Edited ["z"]
  fail_if_success have := dasl_path% Example ["unrequested"]
  trivial

example : lookup WideAcross [.key "cross", .index 2, .key "number"] = some (.bytes "1E+003".toUTF8) :=
  dasl_path% WideAcross ["cross", 2, "number"]
example : lookup WideAcross [.key "late", .index 2, .key "target"] = some (.string "checked") :=
  dasl_path% WideAcross ["late", 2, "target"]
example : lookup WideAcross [.key "late", .index 3] = none := dasl_path% WideAcross ["late", 3]

/-- info: 'Silmaril.Formats.Dasl.Json.Checks.Example.parsed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Example.parsed

/-- info: 'Silmaril.Formats.Dasl.Json.Checks.Example.paths.cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Example.paths.cross

end Silmaril.Formats.Dasl.Json.Checks
