module

import Silmaril.Logic.Lem.Classes.Adapter.ListMinus.Defs
meta import Silmaril.Logic.Lem.Classes.Adapter.ListMinus.Defs

namespace Silmaril.Logic.Lem.Classes.Adapter.ListMinus.Tests
open Elaboration

private def ops := "open import List
class (Skip 'a) val skip : 'a -> list 'a -> bool end
instance (Skip bool) let skip x xs = x end
"

private def body := "let rec keep (xs:list 'a) (ys:list 'a) : list 'a =
  match xs with
  | [] -> []
  | h::tl -> if skip h ys then keep tl ys else h::(keep tl ys)
  end"

private def use := "
assert ok : match keep [false;true;false] [false] with
  | [false;false] -> true
  | _ -> false end"

private def run (t : Surface.Target) (defn : String) :=
  (Standard.linkSources t ((sources false).dropLast ++ [("trial.lem", ops ++ defn)])).map fun d =>
    let b := d.development
    let log := d.prepared.classes.readNotes (w := b.world) b.files.extension.rules_eq
    let ctx := (inventory log (publicNames b.exports)).context
    let q := ctx.qualified.lookup ["Trial", "keep"]
    (q.map fun x => x.needs.map fun g => (g.cls.path, g.param.val), b.claims.map Claim.run)

private def shadow :=
  ((body.replace "keep (xs" "keep (skip : 'a -> list 'a -> bool) (xs").replace "keep tl" "keep skip tl") ++
    use.replace "keep [" "keep (fun a b -> a) ["

#guard [Surface.Target.hol, .isabelle].all fun t =>
  (run t (body ++ use)).toOption == some (some [(["Trial", "Skip"], 0)], [true]) &&
    (run t shadow).toOption == some (none, [true]) &&
    (run t (body.replace "'a" "bool" ++ use)).toOption == some (none, [true]) &&
    !(run t ("val keep : forall 'a. list 'a -> list 'a -> list 'a\n" ++ body)).isOk &&
    !(run t (body.replace "keep tl ys" "keep xs ys")).isOk &&
    !(run t (body.replace "skip h ys" "skip ys h")).isOk

end Silmaril.Logic.Lem.Classes.Adapter.ListMinus.Tests
