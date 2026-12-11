module

import Silmaril.Logic.Lem.Standard.Defs
meta import Silmaril.Logic.Lem.Standard.Defs

/-! Run against the pinned Lem library. The source files remain in that checkout. -/

open Silmaril.Logic.Lem Elaboration

private def slice (s : String) (ranges : List (Nat × Nat)) : String :=
  let lines := s.splitOn "\n"
  String.intercalate "\n" (ranges.flatMap fun (first, last) =>
    (lines.drop (first - 1)).take (last - first + 1))

private def checkField (w : World) (ns : Namespace) (t : Surface.Target) (text : String) : Check Bool := do
  let f ← Surface.parseFileNamed "basic_classes.lem" text
  let [cls, inst] := f.decls | reject default "expected SetType and its default instance"
  let ⟨c, _⟩ ← Classes.Source.readClassIn ns 512 ["Basic_classes"] cls
  let fields := Classes.Adapter.activeFields t cls.val c
  let info := Classes.Adapter.Inventory.add {} (.cls c fields)
  let ⟨v, _⟩ ← info.readInstance ns 512 inst
  let _ ← Classes.Adapter.checkInactive w info.context ns ns.unavailable v inst.span 512
  return fields.isEmpty && !(Classes.Adapter.checkInactive w info.context ns (fun _ => none) v inst.span 512).isOk

private def probe (t : Surface.Target) (bool basic num : String) : Check Bool := do
  let ss := [("basic_classes.lem", slice basic [(5,5), (86,86), (166,204), (263,265)]), ("bool.lem", bool)]
  let fs ← parseSources ss
  (Standard.prepare t fs).bind fun p =>
  let hooks := ((Unavailable.adapter t p.types).combine p.adapter rfl).hooks
  (linkFilesWith _ _ hooks fs).bind fun b => do
    let some m := b.exports.lookup "Basic_classes" | reject default "missing export"
    let checked ← checkField b.world m.exports t (slice basic [(263,269)])
    let names := ["defaultCompare", "defaultLess", "defaultLessEq", "defaultGreater", "defaultGreaterEq"]
    let recorded := names.all fun x =>
      let k := ["Basic_classes", x]
      (m.exports.unavailableAt k).any (fun q => q.params == ["a"]) && b.world.vacant k
    -- Without the next line's overriding inline, this use must stay unavailable.
    let use ← parseSources [("num.lem", slice num [(12,12), (276,277)])]
    let refused := match linkAfter hooks b use with
      | .error e => e.message.contains "unavailable" || e.message.contains "inline body" ||
          e.message.contains "no active definition"
      | .ok _ => false
    let aliasUse ← parseSources [("client.lem", "import Basic_classes
        declare ascii_rep function Basic_classes.defaultLess = `testLess`
        assert bad : testLess true false")]
    return checked && recorded && b.separated && b.claims.map Claim.run == List.replicate 22 true &&
      refused && !(linkAfter hooks b aliasUse).isOk

public def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected the pinned Lem library directory")
  let bool ← IO.FS.readFile (dir ++ "/bool.lem")
  let basic ← IO.FS.readFile (dir ++ "/basic_classes.lem")
  let num ← IO.FS.readFile (dir ++ "/num.lem")
  for t in [Surface.Target.hol, .isabelle] do
    unless ← IO.ofExcept (probe t bool basic num) do
      throw (IO.userError s!"unexpected result for {repr t}")
    IO.println s!"{repr t}: 22 Bool claims, 5 unavailable signatures, inactive SetType and 2 active-use guards passed"
