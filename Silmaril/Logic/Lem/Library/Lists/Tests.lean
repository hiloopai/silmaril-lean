module

public import Silmaril.Logic.Lem.Library.Lists.Defs
public import Silmaril.Logic.Lem.Classes.Source.Defs
public import Silmaril.Logic.Lem.Recursion.Spine.Tests
public import Silmaril.Logic.Lem.Directives.Linker.Hooks
meta import Silmaril.Logic.Lem.Library.Lists.Defs
meta import Silmaril.Logic.Lem.Classes.Source.Defs
meta import Silmaril.Logic.Lem.Recursion.Spine.Tests
meta import Silmaril.Logic.Lem.Directives.Linker.Hooks

/-! # Exact printer syntax and ordinary source-body regressions

Lem excerpts are from 3802cb04b53d5f1096a464e51ecbfb2a750a7ccd,
library/{list,list_extra,sorting}.lem. See NOTICES/Lem/LICENSE.
-/

namespace Silmaril.Logic.Lem.Library.Lists.Tests
open Elaboration

/-- Inventory test for *original bytes*. Uses class lowering to compare
each preceding specification. This does not link the file. -/
public def inventory (t : Surface.Target) (owner text : String) : Check (List String) := do
  let f ← Surface.parseFileNamed (owner.toLower ++ ".lem") text
  let mut specs : List (String × Surface.Scheme) := []
  let mut aliases : List (String × String) := []
  let mut names := []
  for d in f.decls do
    unless active t d.val do continue
    match d.val with
    | .spec x _ ty => specs := (x.val, ty) :: specs
    | .directive (.asciiRep _ .function id x) => aliases := (x, id.root.val) :: aliases
    | .backendModules .openImport _ ns =>
      unless (imports t [owner]).contains ns do reject d.span "unrecognized theory imports"
    | .directive (.termRep _ .function id xs rhs) =>
      let x := (aliases.lookup id.root.val).getD id.root.val
      let k := [owner, x]
      let some ty := specs.lookup x | reject d.span "missing specification"
      let some e := site? t k | reject d.span "unknown list site"
      let ns := Namespace.table [] [] [] {types := [("maybe", Indreln.Source.Adapter.maybeHead)]}
      let cls := fun p => if components p == ["Eq"] then some eqClass else none
      let sig ← Classes.Source.signatureIn ns cls text.length ty
      unless e.scheme == sig.qualified.lower &&
          matchesSite t {path := [owner], visible := ns} id xs rhs k e &&
          !names.contains x do reject d.span ("invalid list site for " ++ x)
      names := x :: names
    | _ => pure ()
  return names.reverse

@[expose] public def directives := "
declare ascii_rep function (::) = `cons`
declare hol      target_rep function cons = infix `::`
declare isabelle target_rep function cons = infix `#`
declare ascii_rep function (++) = `append`
declare hol      target_rep function append = infix `++`
declare isabelle target_rep function append = infix `@`
declare hol      target_rep function reverseAppend = `REV`
declare hol      target_rep function reverse = `REVERSE`
declare isabelle target_rep function reverse = `List.rev`
declare hol      target_rep function foldl = `FOLDL`
declare isabelle target_rep function foldl = `List.foldl`
declare hol      target_rep function foldr = `FOLDR`
declare isabelle target_rep function foldr f b l = `List.foldr` f l b
declare hol      target_rep function filter = `FILTER`
declare isabelle target_rep function filter = `List.filter`"

@[expose] public def sources : Sources :=
  [("client.lem", Recursion.Spine.Tests.client),
   ("list.lem", Recursion.Spine.Tests.library ++ directives)]

private def run (t : Surface.Target) (ss : Sources) :=
  let a := (Recursion.Source.adapter t Core.TypeModel.unit).combine
    ((adapter t _).combine (Directives.Linker.adapter t _) rfl) rfl
  linkSourcesWith _ _ a.hooks ss

#guard [Surface.Target.hol, .isabelle].all fun t =>
  ((run t sources).bind fun b => Recursion.Spine.Tests.results b.development).toOption == some true

private def fails (t : Surface.Target) (src msg : String) : Bool :=
  match run t [("list.lem", src)] with
  | .ok _ => false
  | .error e => e.message.contains msg

#guard fails .hol "let reverse (x : bool) = x
  declare hol target_rep function reverse = `REVERSE`" "pinned scheme"
#guard fails .hol (Recursion.Spine.Tests.library ++ directives ++ "
  declare hol target_rep function foldr = `FOLDR`") "duplicate"
#guard fails .isabelle (Recursion.Spine.Tests.library ++ "
  declare isabelle target_rep function foldr f b l = `List.foldr` f b l") "unexpected list"
#guard fails .hol (Recursion.Spine.Tests.library ++ "
  declare hol target_rep function foldr = `FOLDL`") "unexpected list"

private def extra := "val nth : forall 'a. list 'a -> nat -> 'a
declare hol      target_rep function nth l n = `EL` n l
declare isabelle target_rep function nth     = `List.nth`
val zipSameLength : forall 'a 'b. list 'a -> list 'b -> list ('a * 'b)
declare hol target_rep function zipSameLength l1 l2 = `ZIP` (l1, l2)"

#guard (inventory .hol "List_extra" extra).toOption == some ["nth", "zipSameLength"]
#guard (inventory .isabelle "List_extra" extra).toOption == some ["nth"]
#guard !(inventory .hol "List_extra" (extra.replace "(l1, l2)" "(l2, l1)")).isOk
#guard !(inventory .hol "List_extra" (extra.replace "`EL` n l" "`EL` l n")).isOk

end Silmaril.Logic.Lem.Library.Lists.Tests
