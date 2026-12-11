module

import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written.Linked
import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Split.Example
import Silmaril.Logic.Lem.Library.Lists.Mapping.Tests
meta import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written.Linked
meta import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Split.Example
meta import Silmaril.Logic.Lem.Library.Lists.Mapping.Tests

/-! # Original callbacks, public keys and ordered observations in a later file -/

namespace Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written.Replay
open Elaboration

private def decls := "open import List
type tree = Tip of bool | Names of list (bool * tree) | Many of list tree

let rec walk (t:tree) : list bool = match t with
| Tip b -> [b]
| Names xs -> List.concat (List.map (fun (k,x) -> walk x) xs)
| Many xs -> List.concat (map walk xs)
end
let rec fill (b:bool) (t:tree) : tree = match t with
| Tip old -> Tip b
| Names xs -> Names (List.map (fun (k,x) -> (k, fill b x)) xs)
| Many xs -> Many (List.map (fun x -> fill b x) xs)
end"

private def client := "open import Walk
let example = Names [(false, Many [Tip false; Tip true])]
let marks = match fill true example with
  | Names [(k,Many [Tip x; Tip y])] -> [k;x;y] | _ -> [] end
let original = walk example"

private def run (t : Surface.Target) (lib text : String) (withClient : Bool) : Check (List (List Bool)) :=
  let files := Library.Lists.Mapping.Tests.files lib ++ [("walk.lem", text)] ++
    if withClient then [("client.lem", client)] else []
  (parseSources files).bind fun fs => (Standard.prepare t fs).bind fun p =>
  (linkFilesWith _ _ (adapter p).hooks fs).bind fun dev => do
    for k in ["walk", "fill"] do
      let some site := site? dev ["Walk", k] | reject default ("missing " ++ k)
      have _ := linked site (.adapter p)
    if !withClient then return []
    let _ := dev.world.types
    ["original", "marks"].mapM fun k => do
      let z ← dev.exported ⟨⟨default, "Client"⟩, [⟨default, k⟩]⟩ (.list .bool)
      return z.term.value dev.world.runtime Fin.elim0

private def rejected (t : Surface.Target) (lib text : String) : Bool :=
  match run t lib text false with
  | .ok _ => false
  | .error e => e.span.start.file == "walk.lem"

#guard [Surface.Target.hol, .isabelle].all fun t =>
  let lib := Library.Lists.Mapping.Tests.source
  (run t lib decls true).toOption == some [[false,true], [false,true,true]] &&
    (run t lib (decls.replace "Tip b -> [b]" "Tip b -> (match b with true -> [false] | _ -> [true] end)") true).toOption
      == some [[true,false], [false,true,true]] &&
    rejected t lib (decls.replace "(k, fill b x)" "(b, fill b x)") &&
    rejected t lib (decls.replace "walk x)" "walk t)") &&
    rejected t (lib.replace "count_map f l 0" "[]") decls

private def split (isa : Bool) : Check Bool :=
  let p := Split.Example.prepared isa
  (linkFilesWith _ _ (adapter p).hooks Split.Example.inputs.val).bind fun dev => do
    let some site := site? dev ["Caml_typedef","definitions_snoc"] | reject default "missing equations"
    have _ := linked site (.adapter p)
    let _ := dev.world.types
    let v ← dev.exported ⟨⟨default,"Client"⟩, [⟨default,"ordered"⟩]⟩ .bool
    return v.term.value dev.world.runtime Fin.elim0

#guard [false, true].all fun isa => (split isa).toOption == some true

end Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written.Replay
