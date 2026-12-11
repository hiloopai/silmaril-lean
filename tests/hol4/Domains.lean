module

import Silmaril.Logic.HOL4.FromLem.Word.Signed.Client.Thms
meta import Silmaril.Logic.HOL4.FromLem.Word.Signed.Client.Thms
import tests.lem.library.numbers.Logical
meta import tests.lem.library.numbers.Logical

open Silmaril.Logic HOL4 HOL4.FromLem Basic Lowering
open Word.Signed

private def castFields (w : Word.Width) : List String :=
  let D := Word.Signed.client (fun _ => none) w
  [D.key.thy, D.key.name, Word.Signed.key.thy, Word.Signed.key.name] ++ Domains.typeFields D.scheme.type

private def checkCast {ss} (d : Lem.Standard.Linked .hol ss) (w : Word.Width)
    (inputs : List (BitVec (2 ^ (Word.Signed.input w).level))) : IO Unit := do
  let name := Word.Signed.clientKey w
  let decl := name.name
  let k := ["Casts", decl]
  let some u := Client.check d w k name | throw (IO.userError s!"unexpected cast {decl}")
  unless (Client.check d (Word.Signed.input w) k name).isNone do
    throw (IO.userError "accepted reversed cast widths")
  for sym in [u.original.symbol, u.exported.symbol] do
    for x in inputs do
      unless Client.run d w sym x == x.signExtend (2 ^ w.level) do
        throw (IO.userError s!"signed cast mismatch in {decl}")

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
    -- Continue the complete import, then check all eight definitions in the resulting world.
    let casts ← IO.FS.readFile (System.FilePath.mk src / "casts.lem")
    let .ok next := Lem.Standard.linkAfter d [("casts.lem", casts)] |
      throw (IO.userError "could not link cast client")
    let some cs := Domains.check next | throw (IO.userError "missing type representation or unexpected wrapper")
    for i in comparisons do
      let c := cs.comparisons i
      unless (Comparator.check next (Domains.tyOf i) (Domains.source i) (Domains.name i) (!(Domains.neg i)) c.dict).isNone do
        throw (IO.userError s!"accepted opposite comparison at {Domains.label i}")
      IO.println s!"Checked {Domains.label i} and rejected the opposite polarity."
    unless (Comparator.check next Word.Width.w64.ty ["Domains", "distinctWord"] ⟨"domains", "distinctWord"⟩ true true).isNone do
      throw (IO.userError "accepted wrong source word size")
    IO.println "Matched six HOL4 schemes and normalized equations. Rejected the wrong operand width."
    -- Compare the observed qualified names and ground instances before evaluation.
    let equations ← IO.FS.lines (System.FilePath.mk src / "casts.fields")
    unless equations.toList.map (·.splitOn " ") == [castFields .w32, castFields .w64] do
      throw (IO.userError "wrong HOL4 conversion instance")
    checkCast next .w64 [0, 1, -1, BitVec.intMin 32, BitVec.intMax 32]
    checkCast next .w32
      [0, 1, -1, BitVec.intMin 64, BitVec.intMax 64, 0x80000000, 0xFFFFFFFF7FFFFFFF]
    -- Same type and emitted name, but a different body.
    let wrong := casts.replace "= int32FromInt64 x" "= int32Negate (int32FromInt64 x)"
    let .ok bad := Lem.Standard.linkAfter d [("casts.lem", wrong)] |
      throw (IO.userError "could not link altered cast")
    unless (Client.check bad .w32 ["Casts", "narrow"] ⟨"casts", "narrow"⟩).isNone do
      throw (IO.userError "accepted the negated conversion")
    IO.println "Rejected reversed widths and a negated narrowing."
    IO.println "Checked both cast printers and exercised the two ordinary conversions and their clients."
