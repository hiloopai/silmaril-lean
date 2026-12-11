module

import Silmaril.Logic.Lem.Classes.Adapter.Permutations.Input
meta import Silmaril.Logic.Lem.Classes.Adapter.Permutations.Input

/-! # Ordered clause priority, scoped self and list factory selection -/

namespace Silmaril.Logic.Lem.Classes.Adapter.Permutations.Tests
open Elaboration

private def body := ((sources.getLast?).map Prod.snd).getD ""
private def client := "open import Basic_classes Caml_typedef
instance (Eq bool)
  let (=) x y = y
  let (<>) x y = x
end
assert singleton : list_distinct [true]
assert left : list_distinct [true;false]
assert right : list_distinct [false;true]
assert perm : list_perm [false;false] [true;true]
assert miss : list_perm [false;false] [false;false]
assert arity : list_perm [false] [true;true]"

private def run (t : Surface.Target) (text : String) (probe := client) :=
  (Standard.linkSources t (sources.dropLast ++ [("caml_typedef.lem",text),("use.lem",probe)])).map
    fun p => p.development.claims.map Claim.run

private def signed := (body.replace "let rec list_distinct"
  "val list_distinct : forall 'a. Eq 'a => list 'a -> bool\nlet rec list_distinct").replace
  "let rec list_perm" "val list_perm : forall 'a. Eq 'a => list 'a -> list 'a -> bool\nlet rec list_perm"

-- The changed singleton returns false even though the cons arm on
-- an empty tail would return true. Its reference to xs denotes the
-- complete list and the cons row's xs denotes the smaller one.
private def distinguish := body.replace "[x] -> true" "[x] -> not (List.elem x xs)"
private def fresh := body.replace "x::xs -> not(List.elem x xs) && list_distinct xs"
  "x::ys -> not(List.elem x ys) && list_distinct ys"

#guard [Surface.Target.hol, .isabelle].all fun t =>
  [body, signed, fresh].all (fun s => (run t s).toOption == some [true,true,false,true,false,false]) &&
    (run t distinguish).toOption == some [false,true,false,true,false,false]

private def rejected := [
  body.replace "[x] -> true" "[x] -> unknown",
  body.replace "[x] -> true" "[x] -> list_distinct xs",
  body.replace "x::xs -> not(List.elem x xs)" "x::tail -> not(List.elem x tail)",
  body.replace "x::xs -> not(List.elem x xs)" "list_distinct::xs -> not(List.elem list_distinct xs)",
  body.replace "a::m -> List.concat" "true::m -> List.concat",
  body.replace "perms m" "perms l",
  body.replace "a::m -> List.concat" "_ -> List.concat",
  body.replace "List.elem xs (perms ys)" "List.elem xs (list_perm ys)",
  signed.replace "List.elem xs (perms ys)" "List.elem xs (Caml_typedef.list_perm ys)",
  body.replace "list_perm xs ys = List.elem xs" "list_perm List ys = List.elem List",
  body.replace "list_perm xs ys = List.elem xs" "list_perm perms ys = List.elem perms"]

#guard [Surface.Target.hol, .isabelle].all fun t =>
  rejected.all (fun bad => !(run t bad "").isOk)

-- Pervasives opens an overloaded insert. The recursive call denotes
-- the new local, while the qualified import remains usable.
private def shadow (t : Surface.Target) :=
  let dep := "open import Basic_classes
val insert : forall 'a. Eq 'a => 'a -> 'a -> bool
let insert x y = x = y"
  let probe := "import Dep\n" ++ client ++ "\nassert older : Dep.insert false true"
  (Standard.linkSources t (sources.dropLast ++ [("dep.lem",dep),
    ("caml_typedef.lem","open import Dep\n" ++ body),("use.lem",probe)])).map
      fun p => p.development.claims.map Claim.run

#guard [Surface.Target.hol, .isabelle].all fun t =>
  (shadow t).toOption == some [true,true,false,true,false,false,true]

-- The factory can require an entirely different class on the element.
-- Other.list_perm has the same last component as the recursive name
-- but resolves to an earlier, distinct symbol.
private def factories := "class (Alt 'a) val pick : 'a -> bool end
instance (Alt bool) let pick b = b end
instance forall 'a. Alt 'a => (Eq (list 'a))
  let (=) xs ys = match xs with [] -> false | x :: _ -> pick x end
  let (<>) xs ys = false
end"

private def alternative (t : Surface.Target) :=
  let base := Recursion.Spine.Ordered.Qualified.Lists.sources false
  let list := ((base.getLast?).map Prod.snd).getD ""
  let files := base.dropLast ++ [("list.lem", list ++ "\n" ++ factories),
    ("other.lem", "val list_perm : forall 'a. list 'a -> list (list 'a)\nlet list_perm ys = [ys]"),
    ("test.lem", "import Other
open import List Basic_classes
let rec list_perm xs ys = List.elem xs (Other.list_perm ys)
assert probe : list_perm [true] [false]
assert miss : list_perm [false] [true]")]
  (Standard.linkSources t files).map fun p =>
    let b := p.development
    let log := p.prepared.classes.readNotes (w := b.world) b.files.extension.rules_eq
    let ctx := (inventory log (publicNames b.exports)).context
    let q := ctx.qualified.lookup ["Test","list_perm"]
    (q.map (fun v => v.needs.map fun g => (g.cls.path, g.param.val)), b.claims.map Claim.run)

#guard [Surface.Target.hol, .isabelle].all fun t =>
  (alternative t).toOption == some (some [(["List", "Alt"], 0)], [true,false])

end Silmaril.Logic.Lem.Classes.Adapter.Permutations.Tests
