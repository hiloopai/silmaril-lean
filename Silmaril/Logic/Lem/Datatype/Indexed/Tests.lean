module

import Silmaril.Logic.Lem.Standard.Defs
meta import Silmaril.Logic.Lem.Standard.Defs
import Silmaril.Logic.Lem.Library.Word.Representation
meta import Silmaril.Logic.Lem.Library.Word.Representation

/-! # Indexed declarations, imported constructors and exhaustive record matches -/

namespace Silmaril.Logic.Lem.Datatype.Indexed.Tests
open Elaboration

-- Upstream tests/backends/coq_test.lem, lines 54–59.
private def source := "type v 'a 'b 'c
  = J of 'a
  | K of 'b
  | L of (w 'c)
and w 'a =
  | M of ('a -> 'a) * v nat nat nat"

private def client := "open import Schema
  val x : nat -> v bool bool bool
  let x n = L (M (fun b -> b) (J n))"

private def schemas := "
type packed 'a = list 'a
type root 'a = | Halt of 'a | More of item 2 'a
and item ''w 'b = <| enabled : bool; back : root (packed 'b); mark : 'b; state : pulse ''w |>
and pulse ''n = | Red of bool | Longer of pulse (''n + 1)
type hidden = item 2 bool
type wrapped = | Wrap of hidden"

private def program := "open import Schema
val r : hidden
let r = <| mark = true; state = Longer (Red false); back = Halt [true]; enabled = false |>
let changed = <| r with enabled = true |>
assert prev : r.enabled
assert now : changed.enabled
assert kept : changed.mark
val tree : root bool
let tree = More changed
assert nested : match tree with
  | Halt _ -> false
  | More <| back = Halt [x] |> -> x
  | More _ -> false
end
assert width : match changed.state with
  | Longer (Red b) -> b
  | Longer (Longer _) -> true
  | Red _ -> true
end
assert wrapper : match Wrap r with | Wrap a -> a.mark end"

private def branches := client ++ "
val z : v bool bool nat
let z = K true
assert choice : match z with | J b -> b | K b -> b | L _ -> false end"

-- An empty list witnesses this sort without a nullary alternative.
private def rose := "type rose 'a = | Rose of list ('a * rose (list 'a))"

private def forest := "open import Schema
val leaf : rose (list bool)
let leaf = Rose []
val tree : rose bool
let tree = Rose [(true, leaf)]
assert nested : match tree with | Rose [(b, Rose [])] -> b | _ -> false end"

private def run (t : Surface.Target) (resume : Bool) (defs use : String) : Check (List Bool) :=
  let a := [("schema.lem", defs)]
  let b := [("client.lem", use)]
  let observe {ss} (d : Standard.Linked t ss) := d.development.claims.map Claim.run
  if resume then (Standard.linkSources t a).bind fun first => (Standard.linkAfter first b).map observe
  else (Standard.linkSources t (b ++ a)).map observe

#guard [Surface.Target.hol, .isabelle].all fun t => [false, true].all fun resume =>
  (run t resume source branches).toOption == some [true] &&
  (run t resume rose forest).toOption == some [true] &&
  (run t resume schemas program).toOption == some [false, true, true, true, false, true]

private def rejected (defs use msg : String) :=
  match run .hol false defs use with
  | .ok _ => false
  | .error e => e.message.contains msg

private def cycle := "type x 'a =
  | N of y 'a
and y 'a =
  | O of x 'a"

#guard rejected cycle "open import Schema" "finite constructor"
#guard rejected "type t 'a = Bad of t (t 'a) | End" "open import Schema" "unsupported recursive"
#guard rejected "type t 'a = Bad of (t (list 'a) -> bool) | End" "open import Schema" "unsupported recursive"
#guard rejected "type t ''n = Again of t (''n + 1)" "open import Schema" "finite constructor"
#guard rejected schemas (program ++ " let bad = <| r with mark = true; mark = true |>") "duplicate"
#guard rejected schemas (program ++ " val bad : pulse 3 let bad = r.state") "mismatch"
#guard rejected source (branches ++ " assert bad : match z with | J _ -> true | L _ -> true end") "coverage unproved"

-- A regular schema witness must exclude an indexed allocation at the
-- same path and names, without excluding unrelated declarations.
private def unique : Option (Bool × Bool) :=
  (Standard.linkSources .hol [("schema.lem", source ++ " type u = | Unit")]).toOption.bind fun d => do
    let p := d.prepared.groups
    let g ← p.indexed.head?
    let u ← p.families.head?
    return (decide (Library.Word.Representation.UniqueAt p ⟨g.schema.header, g.schema.group⟩),
      decide (Library.Word.Representation.UniqueAt p u.schema))

#guard unique == some (false, true)

end Silmaril.Logic.Lem.Datatype.Indexed.Tests
