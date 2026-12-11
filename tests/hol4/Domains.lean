module

import Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Domains.Thms
meta import Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Domains.Thms
import tests.lem.library.numbers.Logical
meta import tests.lem.library.numbers.Logical

open Silmaril.Logic HOL4 HOL4.FromLem Basic Lowering

public def main (args : List String) : IO Unit := do
  let [src, lem] := args | throw (IO.userError "expected domains source directory and pinned Lem library")
  let comparisons := [Domains.Op.optional, .sameNat, .sameList, .word .w32, .word .w64, .callbacks]
  let rows ← IO.FS.lines (System.FilePath.mk src / "domains.fields")
  unless rows.toList.map (·.splitOn " ") == comparisons.map Domains.fields do
    throw (IO.userError "wrong HOL4 comparison name, polarity or qualified type")
  let files ← ["bool","basic_classes","function","maybe","num","domains"].mapM fun name => do
    let file := name ++ ".lem"
    return (file, ← IO.FS.readFile (System.FilePath.mk (if name == "domains" then src else lem) / file))
  match Lem.Standard.linkSources .hol files (some Lem.Tests.Numbers.predicates) (some (Lem.Tests.Numbers.reals .hol)) with
  | .error err => throw (IO.userError (toString err))
  | .ok d =>
    IO.println s!"Linked {d.development.files.jobs.length} jobs and {d.development.obligations.length} obligations."
    let some cs := Domains.check d | throw (IO.userError "missing type representation or unexpected wrapper")
    for i in comparisons do
      let c := cs.comparisons i
      unless (Comparator.check d (Domains.tyOf i) (Domains.source i) (Domains.name i) (!(Domains.neg i)) c.dict).isNone do
        throw (IO.userError s!"accepted opposite comparison at {Domains.label i}")
      IO.println s!"Checked {Domains.label i} and rejected the opposite polarity."
    unless (Comparator.check d Word.Width.w64.ty ["Domains", "distinctWord"] ⟨"domains", "distinctWord"⟩ true true).isNone do
      throw (IO.userError "accepted wrong source word size")
    IO.println "Matched six HOL4 schemes and normalized equations. Rejected the wrong operand width."
