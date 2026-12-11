module

import Silmaril.Logic.Lem.Standard.Defs
meta import Silmaril.Logic.Lem.Standard.Defs
import Silmaril.Logic.Lem.Library.Word.Representation
meta import Silmaril.Logic.Lem.Library.Word.Representation
import Silmaril.Logic.Lem.Datatype.Indexed.Fold.Thms
meta import Silmaril.Logic.Lem.Datatype.Indexed.Fold.Defs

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

-- Read an actual export of the first indexed member at Boolean arguments,
-- using the realization retained across the second file.
private def count (t : Surface.Target) (defs use : String) : Option Nat :=
  (Standard.linkSources t [("schema.lem", defs)]).toOption.bind fun first =>
  (Standard.linkAfter first [("client.lem", use)]).toOption.bind fun d => do
  let P := d.prepared.groups
  let g ← P.indexed.attach.head?
  let S := g.val.schema
  if hi : 0 < S.header.names.length then
    let i : S.header.Index := ⟨0, hi⟩
    let b := d.development
    let _ := b.world.types
    have R : S.labels.Realizes b.world.types := b.files.extension.types_eq.symm ▸ P.realizesIndexed _ g.property
    let a : Core.Ty 0 := .named (S.heads i) Adapter.anchor (fun _ => .bool)
    let x ← (b.exported ⟨⟨default, "Client"⟩, [⟨default, "x"⟩]⟩ (.arr .nat a)).toOption
    let tree := x.term.value b.world.runtime Fin.elim0 (7 : Nat)
    return R.nodeCount i (Adapter.anchor, fun _ => ⟨Bool, false⟩) tree
  else none

#guard [Surface.Target.hol, .isabelle].all fun t =>
  count t source client == some 3 &&
  count t rose (forest ++ " let x (n : nat) = tree") == some 2 &&
  count t rose (forest ++ " let x (n : nat) : rose bool = Rose [(true, leaf); (false, leaf)]") == some 3 &&
  count t schemas (program ++ " let x (n : nat) = tree") == some 5

private def rejected (defs use msg : String) :=
  [Surface.Target.hol, .isabelle].all fun t =>
    match run t false defs use with
    | .ok _ => false
    | .error e => e.message.contains msg

private def cycle := "type x 'a =
  | N of y 'a
and y 'a =
  | O of x 'a"

#guard rejected cycle "open import Schema" "finite constructor"
-- The indexed route still cannot use a current head in its arguments.
-- A pure unary iteration now goes to its own checked allocation.
#guard [Surface.Target.hol, .isabelle].all fun t =>
  match Standard.linkSources t [("schema.lem", "type t 'a = Bad of t (t 'a) | End")] with
  | .ok b => b.prepared.groups.indexed.isEmpty && b.prepared.groups.nested.length == 1
  | .error _ => false
#guard rejected "type t 'a = Bad of t (list (t 'a)) | End" "open import Schema" "unsupported recursive"
#guard rejected "type t 'a = Bad of (t (list 'a) -> bool) | End" "open import Schema" "unsupported recursive"
#guard rejected "type t ''n = Again of t (''n + 1)" "open import Schema" "finite constructor"
#guard rejected schemas (program ++ " let bad = <| r with mark = true; mark = true |>") "duplicate"
#guard rejected schemas (program ++ " val bad : pulse 3 let bad = r.state") "mismatch"
#guard rejected source (branches ++ " assert bad : match z with | J _ -> true | L _ -> true end") "coverage unproved"

-- The earlier mutual group has one optional and one mandatory member.
-- Only the first can witness an outer sort that has no base constructor.
private def opt := "type opt 'a = Absent | Present of 'a
and box 'a = Box of 'a
type link 'a = opt (box 'a)"

private def optional := "type tree = Branch of link tree"

private def links := "
val leaf : tree
let leaf = Branch Absent
let top = Branch (Present (Box leaf))
let x (n : nat) = top
assert some : match top with | Branch (Present (Box (Branch Absent))) -> true | _ -> false end
assert none : match leaf with | Branch (Present _) -> true | Branch Absent -> false end"

-- Separate tip positions may hold different outer constructors.
private def bin := "type bin 'a = Tip of 'a | Fork of bin 'a * bin 'a"

private def binary := "type tree = Leaf of bool | Roll of bin tree"

private def fork := "
let branch = Fork (Tip (Leaf false)) (Tip (Roll (Tip (Leaf true))))
let x (n : nat) = Roll branch
assert first : match branch with | Fork (Tip (Leaf b)) _ -> b | _ -> true end
assert second : match Roll branch with | Roll (Fork _ (Tip (Roll (Tip (Leaf b))))) -> b | _ -> false end"

private def nested (t : Surface.Target) (wrapper defs use : String) (flags : List Bool) (n : Nat) :=
  let both := wrapper ++ "\n" ++ defs
  let opens := "open import Schema\n"
  (run t false wrapper (opens ++ defs ++ use)).toOption == some flags &&
  (run t true both (opens ++ use)).toOption == some flags &&
  count t both (opens ++ use) == some n

#guard [Surface.Target.hol, .isabelle].all fun t =>
  nested t opt optional links [true, false] 2 && nested t bin binary fork [false, true] 4

#guard rejected opt "open import Schema type tree = Branch of box tree" "finite constructor"
#guard rejected bin "open import Schema type tree = Branch of bin tree" "finite constructor"
#guard rejected "type sink 'a = Sink of ('a -> bool)"
  "open import Schema type t = Done | Next of sink t" "unsupported recursive"
#guard rejected "type foreign 'a"
  "open import Schema type t = Done | Next of foreign t" "unsupported recursive"
#guard rejected opt "open import Schema type t = Done | Next of opt (t -> bool)" "unsupported recursive"

-- Both Standard models interpret the record. Native Isabelle admission
-- additionally needs a BNF registration for the generated record extension.
private def pairRecord := "type branches 'a = <| west : 'a; east : 'a |>"
private def treeRecord := "type tree = Leaf of bool | Node of branches tree"
private def updateTree := "
val original : branches tree
let original = <| east = Leaf true; west = Leaf false |>
let changed = <| original with east = Node original |>
let x (n : nat) = Node changed
assert westStayed : match changed.west with | Leaf b -> b | _ -> true end
assert eastChanged : match Node changed with
  | Node <| east = Node <| east = Leaf b |> |> -> b
  | _ -> false end
assert originalEast : match original.east with | Leaf b -> b | _ -> false end"

#guard [Surface.Target.hol, .isabelle].all fun t =>
  nested t pairRecord treeRecord updateTree [false, true, true] 5
#guard rejected pairRecord "open import Schema type tree = Node of branches tree" "finite constructor"
-- tests/backends/types.lem line 12. Only f3 contains a recursive child.
private def labeled := "type t5 'a = <| f3 : 'a; f4 : bool |>"
private def usesRecord := "
let r = <| f3 = Leaf; f4 = true |>
let x (n : nat) = Wrap <| r with f3 = Wrap r |>
assert kept : match Wrap r with | Wrap z -> z.f4 | _ -> false end"

private def marked := "type marked 'a = Ended of bool | More of bool * 'a"
private def path := "type path = Step of marked path"
private def trace := "
let tip = Step (Ended false)
let top = Step (More true tip)
assert outer : match top with | Step (More b _) -> b | _ -> false end
assert inner : match top with | Step (More _ (Step (Ended b))) -> b | _ -> true end"

private def batch := "type batch 'a = Kids of list (bool * 'a)"
private def tree := "type tree = Roll of batch tree"
private def visits := "
let tip = Roll (Kids [])
let top = Roll (Kids [(true, tip); (false, tip)])
assert first : match top with | Roll (Kids [(a, _); (_, _)]) -> a | _ -> false end
assert second : match top with | Roll (Kids [(_, _); (b, _)]) -> b | _ -> true end"

#guard [Surface.Target.hol, .isabelle].all fun t =>
  nested t labeled "type tree = Leaf | Wrap of t5 tree" usesRecord [true] 3 &&
  nested t marked path (trace ++ " let x (n : nat) = top") [true, false] 2 &&
  nested t batch tree (visits ++ " let x (n : nat) = top") [true, false] 3
#guard rejected labeled "open import Schema type tree = Wrap of t5 tree" "finite constructor"
#guard rejected "type batch 'a = Kids of (bool * 'a)" ("open import Schema " ++ tree) "finite constructor"
#guard rejected "type batch 'a = Kids of list (bool * ('a -> bool))"
  ("open import Schema " ++ tree) "unsupported recursive"

-- A product domain has four inputs. A curried domain has two inputs
-- at each of two levels. Equal leaves still count as distinct visits.
private def board := "type board 'a = Tile of 'a | Four of ((bool * bool) -> board 'a)"
private def squares := "
let top = Four (fun (a, b) -> Tile (if a then b else true))
assert left : match top with | Four g -> (match g (false,true) with | Tile b -> b | _ -> false end) | _ -> false end
assert right : match top with | Four g -> (match g (true,false) with | Tile b -> b | _ -> true end) | _ -> true end"

private def layered := "type tree = Node of (bool -> bool -> list tree)"
private def levels := "open import Schema
let tip = Node (fun b c -> [])
let x (n : nat) = Node (fun b c -> [tip])"

#guard [Surface.Target.hol, .isabelle].all fun t =>
  let use := "open import Schema\n" ++ squares ++ " let x (n : nat) = top"
  (run t false board use).toOption == some [true, false] &&
  (run t true board use).toOption == some [true, false] &&
  count t board use == some 5 && count t layered levels == some 5

#guard rejected "type tree = Fork of (bool -> tree)" "open import Schema" "finite constructor"
#guard rejected "type tree = Leaf | Fork of (bool -> (tree -> tree))" "open import Schema" "unsupported recursive"
#guard rejected "type tree = Leaf | Fork of ((tree -> bool) -> tree)" "open import Schema" "unsupported recursive"

private def sized := "type sized ''w 'a = Box of 'a
type steps ''n = Leaf of bool | Next of sized (''n + 1) (steps (''n + 2))"

private def sizes := "open import Schema
val x : steps 1
let x = Next (Box (Leaf true))
assert ok : match x with | Next (Box (Leaf b)) -> b | _ -> false end"

#guard [Surface.Target.hol, .isabelle].all fun t => (run t false sized sizes).toOption == some [true]
#guard rejected sized (sizes ++ " val y : steps 2 let y = x") "mismatch"

-- Rebuilding the carrier table for the Cmm substitution must also
-- re-establish the old wrapper's realization. The pattern runs after rebuilding.
private def rebuilt (t : Surface.Target) :=
  let text := "type tid_hol = Tid_hol of nat type tid
    declare hol target_rep type tid = tid_hol\n" ++ opt ++ "\n" ++ optional ++ links
  (Standard.linkSources t [("cmm.lem", text)]).map fun d =>
    (d.prepared.abstracts.length, d.substitutions.length, d.development.claims.map Claim.run)

#guard (rebuilt .hol).toOption == some (1, 1, [true, false])
#guard (rebuilt .isabelle).toOption == some (1, 0, [true, false])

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
