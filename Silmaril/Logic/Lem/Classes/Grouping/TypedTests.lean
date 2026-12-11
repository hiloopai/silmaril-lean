module

import Silmaril.Logic.Lem.Classes.Grouping.Typed
import Silmaril.Logic.Lem.Standard.Defs
meta import Silmaril.Logic.Lem.Standard.Defs

/-! # The fourth component moves across a source tuple boundary -/

namespace Silmaril.Logic.Lem.Classes.Grouping.TypedTests
open Core

private def cls : Class := ⟨["Shapes", "Tag"], [("tag", .arr (.param 0) .bool)], false⟩
private abbrev F : Fragment := ⟨fun _ => Bool⟩
private def p2 : Profile := ⟨cls, ⟨⟨2, .prod (.param 0) (.param 1)⟩, []⟩, false⟩
private def p3 : Profile := ⟨cls, ⟨⟨3, .prod (.param 0) (.prod (.param 1) (.param 2))⟩, []⟩, false⟩
private def two : Entry F := ⟨p2, by decide +kernel, false⟩
private def three : Entry F := ⟨p3, by decide +kernel, true⟩

private def first : List (Ty 0) := [.bool, .bool, .prod .bool .bool]
private def second : List (Ty 0) := [.bool, tuple [.bool, .bool, .bool]]
private def g : Goal 0 := ⟨cls, .prod .bool (.prod .bool (.prod .bool .bool))⟩

-- At every depth and priority, restoration cannot select the other head.
example {rs : List (Entry F)} {q : Evidence F g} (h : Choice rs (tuple first) q) :
    q.root ≠ some two := by
  intro eq
  have := h.tuple_width eq (xs := ([.param 0, .param 1] : List (Ty 2))) rfl
  contradiction

example {rs : List (Entry F)} {q : Evidence F g} (h : Choice rs (tuple second) q) :
    q.root ≠ some three := by
  intro eq
  have := h.tuple_width eq (xs := ([.param 0, .param 1, .param 2] : List (Ty 3))) rfl
  contradiction

private def bare (rs : List (Entry F)) : Option Bool := do
  let .found p := resolve rs 4 g | none
  (p.root).map (·.factory)

private def keyed (rs : List (Entry F)) (xs : List (Ty 0)) : Option Bool := do
  let p ← choose rs 4 g (tuple xs)
  (p.val.root).map (·.factory)

example : bare [three, two] = some true ∧ bare [two, three] = some false := by decide +kernel
example : keyed [three, two] second = some false ∧ keyed [two, three] first = some true := by decide +kernel
example : bare [two] = some false ∧ keyed [two] first = none := by decide +kernel

private def method := "class (Tag 'a) val tag : 'a -> bool end\n"
private def pairOnly := "instance forall 'a 'b. (Tag ('a * 'b)) let tag x = false end\n"
private def triple := "instance forall 'a 'b 'c. (Tag ('a * 'b * 'c)) let tag x = true end\n"
private def values := "
type three = bool * bool * (bool * bool)
type two = bool * (bool * bool * bool)
type first = three
type second = two
let keep x = x
val threeVal : first
let threeVal = (true,true,(true,true))
val twoVal : second
let twoVal = (true,(true,true,true))
"
private def calls := "
let before = tag (keep (threeVal : first))
let after = let x = threeVal in let x = keep twoVal in tag (if true then x else twoVal)
assert a : before
assert b : if after then false else true
"

private def run (t : Surface.Target) (instances extra : String) : Elaboration.Check (List Bool) :=
  (Standard.linkSources t [("shapes.lem", method ++ instances ++ values ++ extra)]).map
    fun d => d.development.claims.map Elaboration.Claim.run

private def conflicts := [
  "let bad = tag (keep (twoVal : first))",
  "let bad = tag (if true then threeVal else twoVal)",
  "let bad = let x = threeVal in let x = keep twoVal in tag (x : first)"]

#guard [Surface.Target.hol, .isabelle].all fun t =>
  (run t (pairOnly ++ triple) calls).toOption == some [true, true] &&
  (run t (triple ++ pairOnly) calls).toOption == some [true, true] &&
  (run t pairOnly "let after = tag twoVal assert a : if after then false else true").toOption == some [true] &&
  !(run t pairOnly "let bad = tag threeVal").isOk &&
  conflicts.all fun s => !(run t (pairOnly ++ triple) s).isOk

end Silmaril.Logic.Lem.Classes.Grouping.TypedTests
