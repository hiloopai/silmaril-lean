module

import tests.lem.standard.Logical
import Silmaril.Logic.Lem.Recursion.Nominal.Predicate.Linked
meta import Silmaril.Logic.Lem.Recursion.Nominal.Predicate.Linked
import Silmaril.Logic.Lem.Recursion.Nominal.Collect.Linked
meta import tests.lem.standard.Logical
meta import Silmaril.Logic.Lem.Recursion.Nominal.Collect.Linked

/-! Replay the original OCaml Light collectors with all transitive library imports. -/

open Silmaril.Logic.Lem Elaboration Recursion.Nominal

private def run (t : Surface.Target) (fs : List Surface.File) : Check Bool :=
  (Standard.prepare t fs (profile := Tests.Standard.mathematical t)).bind fun p =>
  (linkFilesWith _ _ (Predicate.extend p rfl (Collect.adapter p)).hooks fs).bind fun dev => do
    let r := (Collect.rules p.groups t).union p.rules rfl
    let bool := Component.left (a := Predicate.rules p.groups t) (b := r) rfl
    let right := Component.right (a := Predicate.rules p.groups t) (b := r) rfl
    let inc := (Component.left (a := Collect.rules p.groups t) (b := p.rules) rfl).trans right
    for (name, line) in [("is_value_of_expr",447), ("is_non_expansive_of_expr",476),
        ("is_src_typexpr_of_typexpr",505), ("is_definitions_value_of_definitions",515)] do
      let some x := Predicate.check? bool dev ["Caml_typedef", name]
        | reject default ("cannot recover " ++ name)
      unless x.decl.span.start.line == line do reject x.decl.span "wrong recursive site"
    let some x := Collect.check? inc dev ["Caml_typedef", "aux_xs_patternl_of_patternl"]
      | reject default "cannot recover the source equations"
    let some y := Collect.check? inc dev ["Caml_typedef", "ftv_typexpr"]
      | reject default "cannot recover the type variable equations"
    let _ := dev.world.types
    let answer ← dev.exported ⟨⟨default, "Client"⟩, [⟨default, "inspect"⟩]⟩ (.list .bool)
    let observed : List Bool := answer.term.value dev.world.runtime Fin.elim0
    return x.decl.span.start.line == 323 && y.decl.span.start.line == 538 &&
      observed == [true,true,true,false,true,true,false,true,false,true,false,true,false,true]

private def imports (root : System.FilePath) (f : Surface.File) : IO (List Surface.File) := do
  let mut queue := #[f]
  let mut i := 0
  while i < queue.size do
    let some file := queue[i]? | throw (IO.userError "invalid import index")
    for name in dependencies file do
      let path := "library/" ++ name.decapitalize ++ ".lem"
      unless queue.any (·.filename == path) do
        queue := queue.push (← IO.ofExcept (Surface.parseFileNamed path (← IO.FS.readFile (root / path))))
    i := i+1
  return queue.toList

public def main (args : List String) : IO Unit := do
  let root :: clientPath :: mode := args | throw (IO.userError "expected a pinned Lem checkout")
  let name := "examples/ocaml_light/caml_typedef.lem"
  let text ← IO.FS.readFile (System.FilePath.mk root / name)
  let fragment := ((text.splitOn "\n").take 546).zipIdx.map fun (line, n) =>
    if n < 529 || n ≥ 537 then line else ""
  let input := if mode == ["full"] then text else String.intercalate "\n" fragment
  let files ← imports root (← IO.ofExcept (Surface.parseFileNamed name input))
  unless files.length == 18 do throw (IO.userError "unexpected Pervasives import closure")
  let probe ← IO.ofExcept (Surface.parseFileNamed "client.lem" (← IO.FS.readFile clientPath))
  for t in [Surface.Target.hol, .isabelle] do
    let result := run t (probe :: files)
    if mode == ["full"] then
      match result with
      | .ok true => IO.println s!"{repr t}: complete file and client passed."
      | .ok false => throw (IO.userError "wrong collector result")
      | .error e => IO.println s!"{repr t}: complete file blocked at {e}"
    else
      unless ← IO.ofExcept result do throw (IO.userError "wrong collector result")
      IO.println s!"{repr t}: recovered and evaluated six nominal functions through {files.length - 1} imports."
