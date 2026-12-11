module

import tests.lem.library.words.Logical
meta import tests.lem.library.words.Logical
import Silmaril.Logic.Lem.Library.Word.Mixed.Defs
meta import Silmaril.Logic.Lem.Library.Word.Mixed.Defs
import Silmaril.Logic.Lem.Library.Word.Agreement.Joint.Defs
meta import Silmaril.Logic.Lem.Library.Word.Agreement.Joint.Defs
import tests.lem.standard.Logical
meta import tests.lem.standard.Logical

/-! Link the unmodified Machine_word root and its nine imports.
The Python runner verifies the source bundle before invoking Lean.
The mathematical supplies are for checking and linking only. -/

open Silmaril.Logic.Lem Elaboration Library.Word

private def must (b : Bool) (msg : String) : Check Unit :=
  if b then .ok () else reject default msg

/-- Check the entire release root, all selected claims, and the four
typed clients together. No mathematical operation is evaluated. -/
private def checkMachine (t : Surface.Target) (imports : List Surface.File) (m : Surface.File) : Check Nat := do
  let some cls := Mixed.client.val[2]? | reject default "missing mixed client"
  let fs := imports ++ [m, cls]
  let profile := {Tests.Standard.mathematical t with words? := some Tests.Words.release}
  (Standard.linkFiles t fs (profile := profile)).bind fun ⟨p, d⟩ => do
    must (widths.all fun n => (Standard.wordProfile p.size).lookup ("ty" ++ toString n) == some n)
      "lost nominal width"
    for e in catalogue.filter (fun e => e.enabled t && e.owner == ["Machine_word"]) do
      must (d.files.jobs.any (Agreement.declares t e)) ("missing primitive job for " ++ e.name)
      must (Shallow.value? d e.key e.scheme).isSome ("missing binding for " ++ e.name)
    for wide in [true, false] do
      for sign in [true, false] do
        must (Shallow.value? d ["Client", Mixed.name wide sign] (Mixed.scheme wide)).isSome "lost typed cast"
    let injection := ["Machine_word", "ocaml_inject"]
    must (d.world.vacant injection &&
      ((publicNames d.exports).unavailableAt injection).map Signature.scheme == some ocamlInjection)
      "lost type-only OCaml injection"
    let expected : List Key := m.decls.filterMap fun item => do
      guard (active t item.val)
      let .claim _ _ x _ := item.val | none
      return ["Machine_word", x.val]
    let claims : List Key := (d.claims.map (·.key)).filter fun k => k.head? == some "Machine_word"
    must (claims.length == (if t == .hol then 50 else 51) && claims == expected)
      "wrong selected Machine_word claims"
    return claims.length

public def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected a pinned Lem checkout")
  let names := ["bool", "basic_classes", "function", "maybe", "num", "tuple", "list", "string", "show", "machine_word"]
  let files ← names.mapM fun mod => do
    let name := mod ++ ".lem"
    let path := System.FilePath.mk path / "library" / name
    IO.ofExcept ((Surface.parseFileNamed name (← IO.FS.readFile path)).mapError toString)
  let m :: tail := files.reverse | throw (IO.userError "missing file")
  for t in ([.hol, .isabelle] : List Surface.Target) do
    let r ← IO.ofExcept ((checkMachine t tail.reverse m).mapError toString)
    IO.println s!"{repr t} linked all 312 widths, four clients and {r} original Machine_word claims"
