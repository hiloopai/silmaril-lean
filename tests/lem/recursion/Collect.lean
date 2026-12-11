module

import tests.lem.standard.Logical
import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole.Thms
meta import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole.Thms
import Silmaril.Logic.Lem.Recursion.Nominal.Predicate.Linked
meta import Silmaril.Logic.Lem.Recursion.Nominal.Predicate.Linked
import Silmaril.Logic.Lem.Recursion.Nominal.Collect.Linked
meta import tests.lem.standard.Logical
meta import Silmaril.Logic.Lem.Recursion.Nominal.Collect.Linked

/-! Replay the original OCaml Light collectors with all transitive library imports. -/

open Silmaril.Logic.Lem Elaboration Recursion.Nominal

private def members := ["expr", "pattern_matching", "pat_exp", "let_binding", "letrec_bindings", "letrec_binding"]

private def equations : List (String × Nat) :=
  [("shiftt",1276), ("shiftEB",1296), ("definitions_snoc",1336),
    ("remv_tyvar_typexpr",1341), ("remv_tyvar_pattern",1357)] ++
    members.map fun m => ("remv_tyvar_" ++ m, 1387)

private def sites : List (String × Nat) :=
  let single := [("ftv_patternl",576), ("ftv_definitions",792), ("fv_definitions",808),
    ("fl_definitions",814), ("substs_typevar_typexpr",899), ("substs_typevar_patternl",937),
    ("substs_typevar_definitions",1153), ("substs_value_name_definitions",1169),
    ("subst_value_name_definitions",1175)]
  let groups := [("ftv",596), ("fv",660), ("fl",714), ("substs_typevar",957),
    ("substs_value_name",1021), ("subst_value_name",1075)]
  single ++ groups.flatMap fun (fn, line) => members.map fun m => (fn ++ "_" ++ m, line)

private def run (large split : Bool) (t : Surface.Target) (fs : List Surface.File) : Check Bool :=
  (Standard.prepare t fs (profile := Tests.Standard.mathematical t)).bind fun p =>
  (linkFilesWith _ _ (Predicate.extend p rfl (Collect.extend p rfl (Mutual.Written.adapter p))).hooks fs).bind fun dev => do
    let base := (Mutual.Written.rules p.groups t).union p.rules rfl
    let r := (Collect.rules p.groups t).union base rfl
    unless split do
      let bool := Component.left (a := Predicate.rules p.groups t) (b := r) rfl
      let right := Component.right (a := Predicate.rules p.groups t) (b := r) rfl
      let inc := (Component.left (a := Collect.rules p.groups t) (b := base) rfl).trans right
      for (name, line) in [("is_value_of_expr",447), ("is_non_expansive_of_expr",476),
          ("is_src_typexpr_of_typexpr",505), ("is_definitions_value_of_definitions",515)] do
        let some x := Predicate.check? bool dev ["Caml_typedef", name]
          | reject default ("cannot recover " ++ name)
        unless x.decl.span.start.line == line do reject x.decl.span "wrong recursive site"
      let some x := Collect.check? inc dev ["Caml_typedef", "aux_xs_patternl_of_patternl"]
        | reject default "cannot recover the source equations"
      let some y := Collect.check? inc dev ["Caml_typedef", "ftv_typexpr"]
        | reject default "cannot recover the type variable equations"
      unless x.decl.span.start.line == 323 && y.decl.span.start.line == 538 do
        reject default "wrong collector declaration"
    if large || split then
      have owner : Mutual.Written.Owns p.groups ((Predicate.rules p.groups t).union r rfl) :=
        Mutual.Written.Owns.predicate.union (Mutual.Written.Owns.collect.union (.adapter p) rfl) rfl
      let mut seen := []
      let mut count := 0
      let mut operands := 0
      for (name, line) in (if split then equations else sites) do
        let some l := Mutual.site? dev ["Caml_typedef",name] | reject default ("missing traversal " ++ name)
        have _ := Mutual.Written.linked l owner
        have _ := Mutual.Whole.linked l owner
        unless l.loc.start.line == line do reject l.loc ("wrong traversal site for " ++ name)
        unless seen.contains line do
          seen := line :: seen
          operands := operands + (Reconstruction.Whole.operands l.node).length
          for b in l.bs do
            count := count + match b.annotation, b.body.val with
              | some _, .cases (some _) rows => rows.length
              | _, _ => 1
      unless (seen.length, operands, count) == (if split then (6,64,64) else (15,45,220)) do
        reject default "unexpected number of recursive groups, operands or written right-hand sides"
    let _ := dev.world.types
    let answer ← dev.exported ⟨⟨default, "Client"⟩, [⟨default, "inspect"⟩]⟩ (.list .bool)
    let observed : List Bool := answer.term.value dev.world.runtime Fin.elim0
    let expected := if split || large then List.replicate 8 true else
      [true,true,true,false,true,true,false,true,false,true,false,true,false,true]
    return observed == expected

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
  let large := mode.contains "mutual"
  let split := mode.contains "equations"
  let full := mode.contains "full"
  let input :=
    if full then text
    else if large then String.intercalate "\n" ((text.splitOn "\n").take 1251) ++ "\n"
    else if split then
      let lines := ((text.splitOn "\n").take 1470).zipIdx.map fun (line, n) =>
        if n < 304 || (n ≥ 1272 && n < 1321) || n ≥ 1333 then line else ""
      String.intercalate "\n" lines
    else String.intercalate "\n" fragment
  let files ← imports root (← IO.ofExcept (Surface.parseFileNamed name input))
  unless files.length == 18 do throw (IO.userError "unexpected Pervasives import closure")
  let probe ← IO.ofExcept (Surface.parseFileNamed "client.lem" (← IO.FS.readFile clientPath))
  for t in [Surface.Target.hol, .isabelle] do
    let result := run large split t (probe :: files)
    if full then
      match result with
      | .ok true => IO.println s!"{repr t}: complete file and client passed."
      | .ok false => throw (IO.userError "wrong collector result")
      | .error e => IO.println s!"{repr t}: complete file blocked at {e}"
    else
      unless ← IO.ofExcept result do throw (IO.userError "wrong collector result")
      if large || split then
        IO.println (if split then "Checked all 64 original RHSs in 6 split groups."
          else "Checked 45 complete matches with 220 arms in 15 signed groups.")
      let total := if split then equations.length else 6 + if large then sites.length else 0
      let observations := if split || large then 8 else 14
      IO.println s!"{repr t}: recovered {total} functions through {files.length - 1} imports, passed {observations} observations."
