module

meta import Silmaril.Semantics.SQLite.Relational.ForeignKey.Examples
meta import Silmaril.Semantics.SQLite.Relational.ForeignKey.TextNoCase.Examples
meta import Silmaril.Semantics.SQLite.Relational.ForeignKey.AnyToText.Examples
meta import Lean.Data.Json

open Silmaril.SQLite.Relational.ForeignKey.Examples

private meta def textCase (ps cs : List (Option String)) : Lean.Json :=
  let result := Silmaril.SQLite.Relational.ForeignKey.TextNoCase.Examples.observe ps cs
  Lean.Json.mkObj [
    ("parents", Lean.toJson ps), ("children", Lean.toJson cs),
    ("holds", Lean.toJson (result.map (·.1))),
    ("count", Lean.toJson (result.map (·.2.1))),
    ("bad", Lean.toJson (result.map (·.2.2)))]

namespace Silmaril.SQLite.Relational.ForeignKey.AnyToText

private meta def input : SqlValue → Lean.Json
  | .null => .null
  | .text t => Lean.toJson (String.fromUTF8? t.bytes)
  | .integer i => Lean.toJson i.toInt
  | _ => panic! "unsupported test input"

private meta def anyCase (ps : List (Option String)) (cs : List SqlValue) : Lean.Json :=
  let result := Examples.observe ps cs
  let renderings := cs.filterMap fun c => match c with
    | .integer i => some (String.ofList (decimalChars i))
    | _ => none
  Lean.Json.mkObj [
    ("parents", Lean.toJson ps), ("children", Lean.toJson (cs.map input)),
    ("renderings", Lean.toJson renderings),
    ("holds", Lean.toJson (result.map (·.1))),
    ("count", Lean.toJson (result.map (·.2.1))),
    ("bad", Lean.toJson (result.map (·.2.2)))]

meta def anyCases : List Lean.Json :=
  let txt := fun s => SqlValue.text (.utf8 s)
  let lo := "-9223372036854775808"
  let hi := "9223372036854775807"
  [anyCase [some "7"] [.integer 7, txt "7", txt "007", .null],
   anyCase [some "007"] [.integer 7, txt "007", .integer 7],
   anyCase [some "-7"] [.integer (-7), txt "-07", .integer 7],
   anyCase [some "0"] [.integer 0, txt "-0", txt "+0"],
   anyCase [some lo, some hi] [.integer Int64.minValue, .integer Int64.maxValue, txt lo, txt hi],
   anyCase [some "-09223372036854775808", some "09223372036854775807"]
     [.integer Int64.minValue, .integer Int64.maxValue],
   anyCase [some "Ab"] [txt "aB", txt "Ab ", .integer 7],
   anyCase [none, none] [.null, .integer 0, txt "0"],
   anyCase [] [.integer 7, .null]]

end Silmaril.SQLite.Relational.ForeignKey.AnyToText

#eval
  IO.println (Lean.Json.mkObj [
    ("names", Lean.toJson nameCases),
    ("indices", Lean.toJson indexCases),
    ("scalars", Lean.toJson scalarCases),
    ("anyToText", Lean.toJson Silmaril.SQLite.Relational.ForeignKey.AnyToText.anyCases),
    ("textNoCase", Lean.toJson [
      textCase [] [], textCase [] [none], textCase [] [none, some "Ab"],
      textCase [none, none] [some "Ab", none],
      textCase [none, some "Ab", none] [some "aB", none, some "aB"],
      textCase [some "Ab"] [some "aB", some "Ab ", some "Ab ", some "xyz"],
      textCase [some "ÉA"] [some "Éa", some "éa"],
      textCase [some ""] [some "", some " ", none]]),
    ("actions", Lean.toJson actionCases)]).compress
