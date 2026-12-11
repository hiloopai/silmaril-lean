module

import Silmaril.Logic.HOL4.FromLem.Word.Signed.Ordinary.Thms
meta import Silmaril.Logic.HOL4.FromLem.Word.Signed.Ordinary.Thms
import Silmaril.Logic.HOL4.FromLem.Shared.Ports
meta import Silmaril.Logic.HOL4.FromLem.Shared.Ports
import Silmaril.Logic.HOL4.FromLem.Family.Generated.Thms
meta import Silmaril.Logic.HOL4.FromLem.Family.Generated.Thms
import tests.lem.standard.Logical
meta import tests.lem.standard.Logical

open Silmaril.Logic HOL4 HOL4.FromLem Basic Lowering
open Word.Signed

open HOL4.FromLem.Shared in
/-- Compile both clients and the seven unmodified imports in one
signature. Inspect syntax without forcing any primitive value. -/
private def joint {t reg w fs} (b : Lem.Elaboration.Build t reg w fs) : Bool :=
  if ok : recognized b then
    letI := equality ok
    let L := (prepare b Family.Generated.library).val
    let out := compile L
    let rows := out.equations.map Prod.snd ++ out.goals.map Prod.snd
    let actual := rows.flatMap (fun row => (occurrences row.2).map (·.key))
    out.equations.length == 512 && out.goals.length == 609 &&
      out.equations.map Prod.fst == (Lem.ToHOL.Shared.collect b).equations.map Prod.fst &&
      rows.map Sigma.fst == (Lem.ToHOL.Shared.entries b).map Sigma.fst &&
      actual.length == 14900 && actual.eraseDups.length == 708 &&
      actual == (used b).attach.map (fun k => (L k).key)
  else false

private def castFields (w : Word.Width) : List String :=
  let D := Word.Signed.client (fun _ => none) w
  [D.key.thy, D.key.name, Word.Signed.key.thy, Word.Signed.key.name] ++ Domains.typeFields D.scheme.type

private def checkCast {ss} {d : Lem.Standard.Linked .hol ss} (batch : Ordinary.Batch d) (w : Word.Width)
    (inputs : List (BitVec (2 ^ (Word.Signed.input w).level))) : IO Unit := do
  let name := Word.Signed.clientKey w
  let decl := name.name
  let k := ["Casts", decl]
  let u := (batch.casts w).client
  unless (Client.check d (Word.Signed.input w) k name).isNone do
    throw (IO.userError "accepted reversed cast widths")
  for sym in [u.original.symbol, u.exported.symbol] do
    for x in inputs do
      unless Client.run d w sym x == x.signExtend (2 ^ w.level) do
        throw (IO.userError s!"signed cast mismatch in {decl}")

/-- Both mutations keep the cast wrappers and HOL directives. Only one
conversion uses the changed literal, whereas both use the dictionary. -/
private def checkMutations (files : Lem.Elaboration.Sources) (casts : String) : IO Unit := do
  let inputs := files.filter fun (f, _) => ["bool.lem","basic_classes.lem","num.lem"].contains f
  let run (label before after : String) (acceptNarrow : Bool) := do
    let wrong := inputs.map fun (f, text) => (f, if f == "num.lem" then text.replace before after else text)
    let .ok d := Lem.Standard.linkSources .hol (wrong ++ [("casts.lem", casts)])
        (profile := Lem.Tests.Standard.mathematical .hol) | throw (IO.userError s!"{label} did not link")
    let some u := Client.check d .w64 ["Casts", "widen"] (clientKey .w64) |
      throw (IO.userError s!"{label} changed the widening wrapper")
    let some n := Client.check d .w32 ["Casts", "narrow"] (clientKey .w32) |
      throw (IO.userError s!"{label} changed the narrowing wrapper")
    unless (Ordinary.check d .w64 u.original.symbol).isNone &&
        Client.run d .w64 u.exported.symbol 1#32 == -1#64 do
      throw (IO.userError s!"missed {label}")
    let expected := if acceptNarrow then 1#32 else -1#32
    unless (Ordinary.check d .w32 n.original.symbol).isSome == acceptNarrow &&
        Client.run d .w32 n.exported.symbol 1#64 == expected do
      throw (IO.userError s!"unexpected narrowing result for {label}")
    IO.println s!"Rejected {label}. Widening maps 1 to −1. Narrowing accepted = {acceptNarrow}."
  run "a changed Ord integer field" "let (<) = integerLess" "let (<) = integerGreater" false
  run "a changed int64 threshold" "if (i < 0) then (~ abs_int64)" "if (i < 2) then (~ abs_int64)" true

public def main (args : List String) : IO Unit := do
  let [src, lem] := args | throw (IO.userError "expected domains source directory and pinned Lem library")
  let comparisons := [Domains.Op.optional, .sameNat, .sameList, .word .w32, .word .w64, .callbacks]
  let rows ← IO.FS.lines (System.FilePath.mk src / "domains.fields")
  unless rows.toList.map (·.splitOn " ") == comparisons.map Domains.fields do
    throw (IO.userError "wrong HOL4 comparison name, polarity or qualified type")
  let files ← ["bool","basic_classes","function","tuple","maybe","num","list","domains"].mapM fun name => do
    let file := name ++ ".lem"
    return (file, ← IO.FS.readFile (System.FilePath.mk (if name == "domains" then src else lem) / file))
  match Lem.Standard.linkSources .hol files (profile := Lem.Tests.Standard.mathematical .hol) with
  | .error err => throw (IO.userError (toString err))
  | .ok d =>
    IO.println s!"Linked {d.development.files.jobs.length} jobs and {d.development.obligations.length} obligations."
    -- Continue the complete import, then check all eight definitions in the resulting world.
    let casts ← IO.FS.readFile (System.FilePath.mk src / "casts.lem")
    let .ok next := Lem.Standard.linkAfter d [("casts.lem", casts)] |
      throw (IO.userError "could not link cast client")
    unless joint next.development do throw (IO.userError "unexpected joint HOL4 history or declarations")
    IO.println "Compiled 512 equations and 609 claims. Checked 14,900 uses of 708 HOL4 declarations."
    let some batch := Ordinary.batch? next | throw (IO.userError "failed to certify the eight linked definitions")
    let cs := batch.comparisons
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
    checkCast batch .w64 [0, 1, -1, BitVec.intMin 32, BitVec.intMax 32]
    checkCast batch .w32
      [0, 1, -1, BitVec.intMin 64, BitVec.intMax 64, 0x80000000, 0xFFFFFFFF7FFFFFFF]
    -- Same type and emitted name, but a different body.
    let wrong := casts.replace "= int32FromInt64 x" "= int32Negate (int32FromInt64 x)"
    let .ok bad := Lem.Standard.linkAfter d [("casts.lem", wrong)] |
      throw (IO.userError "could not link altered cast")
    unless (Client.check bad .w32 ["Casts", "narrow"] ⟨"casts", "narrow"⟩).isNone do
      throw (IO.userError "accepted the negated conversion")
    IO.println "Rejected reversed widths and a negated narrowing."
    IO.println "Certified both ordinary cast bodies and checked all eight generated functions."
    checkMutations files casts
