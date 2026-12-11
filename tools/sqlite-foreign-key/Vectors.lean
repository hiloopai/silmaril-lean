module

meta import Silmaril.Semantics.SQLite.Relational.ForeignKey.Examples
meta import Silmaril.Semantics.SQLite.Relational.ForeignKey.TextNoCase.Examples
meta import Lean.Data.Json

open Silmaril.SQLite.Relational.ForeignKey.Examples

private meta def textCase (ps cs : List (Option String)) : Lean.Json :=
  let result := Silmaril.SQLite.Relational.ForeignKey.TextNoCase.Examples.observe ps cs
  Lean.Json.mkObj [
    ("parents", Lean.toJson ps), ("children", Lean.toJson cs),
    ("holds", Lean.toJson (result.map (·.1))),
    ("count", Lean.toJson (result.map (·.2.1))),
    ("bad", Lean.toJson (result.map (·.2.2)))]

#eval
  IO.println (Lean.Json.mkObj [
    ("names", Lean.toJson nameCases),
    ("indices", Lean.toJson indexCases),
    ("scalars", Lean.toJson scalarCases),
    ("textNoCase", Lean.toJson [
      textCase [] [], textCase [] [none], textCase [] [none, some "Ab"],
      textCase [none, none] [some "Ab", none],
      textCase [none, some "Ab", none] [some "aB", none, some "aB"],
      textCase [some "Ab"] [some "aB", some "Ab ", some "Ab ", some "xyz"],
      textCase [some "ÉA"] [some "Éa", some "éa"],
      textCase [some ""] [some "", some " ", none]]),
    ("actions", Lean.toJson actionCases)]).compress
