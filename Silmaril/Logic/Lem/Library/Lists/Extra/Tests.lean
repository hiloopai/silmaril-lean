module

public import Silmaril.Logic.Lem.Library.Lists.Defs
import Silmaril.Logic.Lem.Library.Lists.Extra.Thms
import Silmaril.Logic.Lem.Library.Adapter.Defs
import Silmaril.Logic.Lem.Pattern.Linker.Defs
public import Silmaril.Logic.Lem.Elaboration.Defs
meta import Silmaril.Logic.Lem.Library.Adapter.Defs
meta import Silmaril.Logic.Lem.Library.Lists.Defs
meta import Silmaril.Logic.Lem.Pattern.Linker.Defs
meta import Silmaril.Logic.Lem.Elaboration.Defs

/-! # Ordinary patterns, scalar failwith and both selected list printers -/

namespace Silmaril.Logic.Lem.Library.Lists.Extra.Tests
open Elaboration

/-- Excerpts from library/{assert_extra,list_extra}.lem at
3802cb04b53d5f1096a464e51ecbfb2a750a7ccd. See NOTICES/Lem/LICENSE. -/
@[expose] public def sources : Sources :=
  [("assert_extra.lem", "val failwith : forall 'b. string -> 'b"),
   ("list_extra.lem", "open import Assert_extra
val head : forall 'a. list 'a -> 'a
let head l = match l with | x::xs -> x | [] -> failwith \"List_extra.head of empty list\" end
declare hol      target_rep function head = `HD`
declare isabelle target_rep function head = `List.hd`
val tail : forall 'a. list 'a -> list 'a
let tail l = match l with | x::xs -> xs | [] -> failwith \"List_extra.tail of empty list\" end
declare hol      target_rep function tail = `TL`
declare isabelle target_rep function tail = `List.tl`"),
   ("client.lem", "open import List_extra
assert first : head [false; true]
assert second : head (tail [false; true])
assert empty : head ([] : list bool)
assert emptyTail : head (tail ([] : list bool))")]

private def run (t : Surface.Target) : Check (List Bool) :=
  let policies := (Library.Adapter.adapter t .unit).combine
    ((Lists.adapter t _).combine (Pattern.Linker.adapter t _) rfl) rfl
  (linkSourcesWith _ _ policies.hooks sources).map fun b => b.development.claims.map Claim.run

#guard [Surface.Target.hol, .isabelle].all fun t => (run t).toOption == some [false, true, false, false]

end Silmaril.Logic.Lem.Library.Lists.Extra.Tests
