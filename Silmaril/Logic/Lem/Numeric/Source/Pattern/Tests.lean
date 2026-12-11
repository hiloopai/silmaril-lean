module

import Silmaril.Logic.Lem.Numeric.Adapter.Constrained.Integration
meta import Silmaril.Logic.Lem.Numeric.Adapter.Constrained.Integration
import Silmaril.Logic.Lem.Numeric.Adapter.Standard.Thms
meta import Silmaril.Logic.Lem.Standard.Defs
import Silmaril.Logic.Lem.Numeric.Source.Pattern.Thms

/-! # Total vector patterns and polymorphic calls through the standard linker

Original bindings from reMs Lem 3802cb04, tests/ident_backend
(basic_pats.lem, basic_exprs.lem, basic_type.lem and basic_typedefs.lem, NOTICES/Lem/LICENSE).
-/

namespace Silmaril.Logic.Lem.Numeric.Source.PatternTests
open Adapter.Constrained.Integration (run)

public def fixed := "let test26 [| x ; y; |] = x
let test27 [| [| x; |] [| y; z; |] |] = x"

public def types := "let test11 ( x : vector bool ''a) = x
let test12 ( x : vector bool 1) = x
let test13 ( x : vector bool (1 + 2) ) = x
let test14 ( x : vector bool (''a + ''b) ) = x
let test15 ( x : vector bool (''a + (2 * ''b)) ) = x
let test16 (x : vector bool 8 ) = (test11 x)
let test18 ( x : vector bool (''b + (''a + ''b)) ) = test15 x
let test19 ( x : vector bool (''a + (''b + ''a)) ) = test11 (x.[ 0 .. ''a])"

public def aliases := "type t29 = <| fn9 : nat |>
type t30 ''a 'b = vector 'b ''a
type t31 ''a = vector (t30 ''a t29) 32
type t32 ''a = vector (t31 (''a + 32)) 64"

/-- A separate file sees the nominal record through all three abbreviations.
The companion cube labels every position with its ordinal. -/
public def cube := "open import Basic_typedefs
val lastRecord : forall ''n. t32 ''n -> t29
let lastRecord xs = ((xs.[63]).[31]).[''n + 31]
type cube ''n 'a = t30 64 (t30 32 (t30 (''n + 32) 'a))
val endCell : forall 'a ''n. cube ''n 'a -> 'a
let endCell xs = let [| rest [|last|] |] = (xs.[63]).[31] in last"

private def path (file x : String) : Surface.Path := ⟨⟨default, file⟩, [⟨default, x⟩]⟩

private def original (t : Surface.Target) : Bool := Id.run do
  let ss := [("basic_pats.lem", fixed), ("basic_type.lem", types), ("cube.lem", cube),
    ("basic_typedefs.lem", aliases), ("use.lem", "open import Basic_pats Basic_type
     assert a : test26 [|true;false|]
     assert b : test27 [|false;true;true|]
     val v : vector bool 1 let v = test19 [|true;false;false|]
     assert c : v.[0]")]
  let .ok d := Standard.linkSources t ss | return false
  unless d.development.claims.map Elaboration.Claim.run == [true, false, true] do return false
  let h := d.development.files.extension.types_eq.trans d.prepared.vectors.symm
  let M := d.development.world.runtimeAt h
  let vec : Core.Ty 0 := Vector.vec .bool 10
  let .ok u := d.specialize (path "Basic_type" "test18") [3,4] [] (.arr vec vec) | return false
  let f := @Core.Term.value _ (Vector.types d.prepared.types) _ _ M u.term Fin.elim0
  unless (List.finRange 10).all (fun i => f (fun j => i == j) i) do return false
  let shape := fun a : Core.Ty 0 => Vector.vec (Vector.vec (Vector.vec a 34) 32) 64
  let r : Core.Ty 0 := .named ⟨["Basic_typedefs"], "t29", 0, 0⟩ Fin.elim0 Fin.elim0
  unless (d.specialize (path "Cube" "lastRecord") [2] [] (.arr (shape r) r)).isOk do return false
  let .ok u := d.specialize (path "Cube" "endCell") [2] [.nat] (.arr (shape .nat) .nat) | return false
  let get := @Core.Term.value _ (Vector.types d.prepared.types) _ _ M u.term Fin.elim0
  return (show Nat from get (fun i j k => (i.val * 32 + j.val) * 34 + k.val)) == 69631 &&
    !(d.specialize (path "Cube" "endCell") [1] [.nat] (.arr (shape .nat) .nat)).isOk

/-- Use the real Basic_classes equality, including the empty middle. -/
public def edges := "open import Basic_classes
val edges : forall 'a ''n. Eq 'a; ''n >= 0 => vector 'a (''n + 2) -> bool
let edges [| [| x |] mid [| y |] |] = x = y
assert emptyMiddle : edges [|true;true|]
assert unequal : edges [|false;true;true|]"

private def patterns := "
class (C 'a) val keep : 'a -> bool end
instance (C bool) let keep x = x end
val testC : forall 'a ''n. C 'a; ''n >= 1 => vector 'a (''n + 2) -> bool
let testC [| [|x|] (mid : vector 'a ''n) [|_|] |] = if keep x then keep mid.[0] else false
assert a : testC [|true;false;true|]
assert b : testC [|true;true;false|]
let endPair ([| before [|z|] |] : vector 'a (''n + 1)) = z
assert c : endPair [|false;true|]
val two : forall ''n. ''n = 2 => vector bool ''n -> bool
let two v = match v with ([|x; y|] as all) -> if x then y else all.[0] end
assert d : two [|true;false|]
val first : forall ''n. vector bool (1 + ''n) -> bool
let first = function [| [|keep|] tail |] -> keep end
assert e : first [|true|]
val concrete : forall ''n. vector bool (1 + ''n) -> bool
let concrete v = let [| [|x|] rest |] = v in keep x
assert f : concrete [|true|]
val split : forall ''n ''m. vector bool (''m + ''n) -> vector bool ''m -> vector bool ''n
let split [| (xs : vector bool ''m) ys |] _ = ys
assert g : (split [|true;false|] [|true|]).[0]"

-- The vector block of basic_exprs.lem is commented out. Its weak
-- inequality admits equal widths, including two empty inputs.
private def weak := "val test81 : forall ''x ''y . ''x >= ''y => vector bit ''x -> vector bit ''y -> bit
let test81 v _ = v.[''y]"

private def bad : List String := [weak,
  "val f : forall ''w. vector bool ''w -> bool let f [|x|] = x",
  "val f : forall ''w. vector bool (''w + 2) -> bool let f [|x;y|] = x",
  "val f : forall ''w. vector bool ''w -> bool let f [| xs ys |] = true",
  "val f : forall ''w. vector bool (''w + 1) -> bool let f [| [|x|] y |] = y.[0]",
  "val f : forall ''w. vector bool (''w + 1) -> bool let f [| [|true|] y |] = true",
  "val f : forall ''w. vector bool (''w + 1) -> bool let f [| [|x|] (y : vector bit ''w) |] = x",
  "val f : forall ''w. bool -> vector bool (''w + 1) -> bool let f x [| [|x|] y |] = x",
  "val f : forall ''w. vector bool (''w + 1) -> bool let f [| [|x|] x |] = true",
  "type t = | X val f : forall ''w. vector t (''w + 1) -> bool let f [| [|X|] y |] = true",
  "let f (v : vector bool (''a + ''b)) = ''a let g (v : vector bool (''x + ''y)) = f v",
  "let f (v : vector bool (''a + 2 * ''b)) = ''a
   let g (v : vector bool (''x + 2 * ''y + ''x * ''y)) = f v"]

#guard [Surface.Target.hol, .isabelle].all original
#guard [Surface.Target.hol, .isabelle].all fun t =>
  (run t [("strict.lem", weak.replace ">= ''y" ">= ''y + 1")]).isOk &&
  (run t [("client.lem", patterns)]).toOption == some [false, true, true, false, true, true, false] &&
  (bad.map fun s => match run t [("bad.lem", s)] with | .error d => d.message | .ok _ => "") ==
    ["unproved strict index bound", "unproved vector pattern element bound", "vector pattern does not fill its input",
     "ambiguous vector pattern widths", "unproved strict index bound",
     "unsupported or refutable numeric pattern", "numeric pattern annotation mismatch",
     "duplicate parameter", "duplicate parameter", "constructor in numeric pattern",
     "undetermined or inconsistent numeric instance", "inconsistent nominal or type arguments"]

end Silmaril.Logic.Lem.Numeric.Source.PatternTests
