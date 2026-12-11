module

import Silmaril.Logic.Lem.Numeric.Shallow.Indexed.Thms
import Silmaril.Logic.Lem.Numeric.Adapter.Nominal.Symbolic.Tests
meta import Silmaril.Logic.Lem.Numeric.Adapter.Nominal.Symbolic.Tests
import Silmaril.Logic.Lem.Numeric.Shallow.Forward
import Silmaril.Logic.Lem.Numeric.Shallow.Indexed.Operands
meta import Silmaril.Logic.Lem.Numeric.Shallow.Indexed.Defs
meta import Silmaril.Logic.Lem.Numeric.Shallow.Indexed.Operands

/-! # Inference through sized applications on the two Standard targets -/

namespace Silmaril.Logic.Lem.Numeric.Indexed
open Elaboration (Sources)

-- reMs Lem 3802cb04b53d5f1096a464e51ecbfb2a750a7ccd,
-- tests/ident_backend/basic_type.lem lines 7 and 9 (NOTICES/Lem/LICENSE).
private def basic := "type t3 ''a = E of vector bool ''a

type t4 ''a = F of t3 ''a"

private def decl := "type tag ''w 'a = Tag of vector 'a ''w
and pack 'a ''w ''j = Pack of tag ''w 'a"
private def payload := decl ++ "
let payload x : tag ''n 'a = Tag x"
private def wrap := "let mk x : pack 'a ''n ''p = Pack (payload x)"
private def raw := "let mk x : pack 'a ''n ''p = Pack x"
private def sum := payload.replace "of tag ''w 'a" "of tag (''w + ''j) 'a"
private def shift := payload.replace "of tag ''w 'a" "of tag (''w + 1) 'a"
private def forwarded := wrap ++ "
let pass v : pack 'a ''i ''j = mk v
let read (p : pack bool 2 7) = match p with Pack (Tag xs) -> xs.[1] end
let yes : pack bool 2 7 = pass [|false;true|]
let no : pack bool 2 7 = pass [|true;false|]
assert hit : read yes
assert miss : read no"

private def first := decl ++ "
let first (x : vector 'a ''n) (y : vector 'a ''n) = Tag x"
private def inputs {ss : Sources} (_ : Shallow.Parsed ss) := ss
private def use (lib code : String) : Sources :=
  [("nodes.lem", lib), ("client.lem", "open import Nodes\n" ++ code)]

private def independent := "type tag ''w 'a = Tag of vector 'a ''w
let keep (x : vector 'a ''k) (y : vector 'b ''n) = x"
private def reorder := "let mk (y : vector 'a ''i) x : tag ''j 'b = Tag (keep x y)"
private def readback := "
let read (p : tag 2 bool) = match p with Tag xs -> (xs : vector bool 2).[1] end
assert yes : read (mk [|false|] [|false;true|])
assert no : read (mk [|true|] [|true;false|])"

/-- Pinned typechecking and expected Standard observations. Rejection
is distinct from successful installation with no assertions. -/
public def cases : List (String × List (String × String) × Bool × Option (List Bool)) :=
  [("basic", use basic "let mk x = (F (E x) : t4 ''n)", true, some []),
   ("bareE", use basic "let mk = E", true, some []),
   ("etaE", use basic "let mk x = E x", true, some []),
   ("bareF", use basic "let mk = F", true, some []),
   ("etaF", use basic "let mk x = F x", true, some []),
   ("alias", use ("module N = struct " ++ basic ++ " end")
     "module Q = Nodes.N include Q module R = struct let one = Q.E end let mk x = R.one x", true, some []),
   ("chain", use independent "let pass x = (keep x) let mk x = fun y -> pass (x) y", true, some []),
   ("overapply", use basic "let mk x y = E x y", false, none),
   ("bareNested", use basic "let mk x = F (E x)", false, none),
   ("lists", inputs nodes ++ inputs client, true, some []),
   ("phantom", use payload forwarded, true, some [true, false]),
   ("conditional", use payload (wrap ++ "
let pick b u v : pack 'a ''i ''j = if b then mk u else mk v"), true, some []),
   ("mixed", use first "let mk x (y : vector 'a ''i) : pack 'a ''i ''j = Pack (first y x)", true, some []),
   ("scale", use "let twice (v : vector bool (2 * ''w)) = v"
     "let mk x : vector bool (2 * ''n) = twice x", true, some []),
   ("nominal", inputs Operands.nodes ++ inputs Operands.client, true, some []),
   ("nominalTyped", inputs Operands.nodes ++ inputs Operands.annotated, true, some []),
   ("joint", use independent (reorder ++ readback), true, some [true, false]),
   ("jointTyped", use independent (reorder.replace ") x :" ") (x : vector 'b ''j) :" ++ readback),
     true, some [true, false]),
   ("operand", use independent "let mk x y : tag ''i 'a = Tag (keep x (y : vector 'a ''i))", true, some []),
   ("noResult", use (independent.replace "vector 'b ''n" "vector 'a ''k")
     "let mk x (y : vector 'a ''i) = keep x y", true, some []),
   ("partial", use independent "let mk x : vector 'b ''n -> vector 'a ''k = keep x", true, some []),
   ("typeConflict", use (independent.replace "vector 'b ''n" "vector 'a ''n") reorder, false, none),
   ("sizeConflict", use (independent.replace "vector 'b ''n" "vector 'b ''k") reorder, false, none),
   ("wrongHead", use decl "let mk x : pack 'a ''n ''p = Tag x", false, none),
   ("clash", use decl "let mk x : pack 'a ''n ''p = Pack (Tag (x : vector 'a 2))", false, none),
   ("shadow", use payload "let mk (payload : bool) x : pack 'a ''n ''p = Pack (payload x)", false, none),
   ("repeated", use (first.replace "(y : vector 'a ''n)" "(y : bool)")
     "let mk x : pack 'a ''i ''j = Pack (first x x)", false, none),
   ("groupClash", use decl "let mk x : tag ''n (bool * bool * bool) = Tag (x : vector (bool * (bool * bool)) ''n)",
     false, none),
   ("grouped", use decl "let mk x : tag ''n (bool * (bool * bool)) = Tag x", true, some []),
   ("hidden", use (decl ++ "
val payload : forall 'a ''w ''h. vector 'a ''w -> tag ''w 'a
let payload x = Tag x") wrap, true, none),
   ("noRange", use (decl ++ "
val payload : forall 'a ''w. ''w >= 1 => vector 'a ''w -> tag ''w 'a
let payload x = Tag x") wrap, true, none),
   ("split", use "let keep (v : vector bool (''w + (2 * ''p))) = v"
     "let mk x : vector bool (''n + (2 * ''k)) = keep x", true, some []),
   ("extra", use "let keep (v : vector bool ''w) (a : 'a) = v"
     "let mk x y : vector bool ''n = keep x y", true, some []),
   ("sumField", use sum raw, true, some []),
   ("shiftField", use shift raw, true, some []),
   ("sum", use sum wrap, false, some []),
   ("shift", use shift wrap, false, some [])] ++ Adapter.Nominal.Symbolic.cases

private def check (t : Surface.Target) (ss : Sources) (expected : Option (List Bool)) : Bool := Id.run do
  let [lib, user] := ss | return false
  let .ok base := Standard.linkSources t [lib] | return false
  for result in [Standard.linkSources t [lib, user], Standard.linkAfter base [user]] do
    match result with
    | .ok d =>
      unless (d.development.world.familyAt ["Client", "mk"]).isSome &&
        some (d.development.claims.map Elaboration.Claim.run) == expected do return false
    | .error _ => if expected.isSome then return false
  return true

#guard [Surface.Target.hol, .isabelle].all fun t =>
  cases.all (fun (_, ss, _, expected) => check t ss expected)

-- Matching the same polynomial by renaming its two variables does not
-- show that a width determines their values.
#guard
  let a : Ty 0 2 := .vector .bool (.add (.var 0) (.mul (.lit 2) (.var 1)))
  let s : Scheme 0 2 := ⟨[], .arr a a⟩
  (Adapter.select s [] [(a, a)] default).isOk && (Adapter.determine? s [] a a default).isNone

-- Neither the second operand nor the result alone determines keep.
-- Also check the actual nested client's exported order of both kinds.
#guard
  let x := Ty.vector (.param 0) (.var 0)
  let y := Ty.vector (.param 1) (.var 1)
  let s : Scheme 2 2 := ⟨[], .arr x (.arr y x)⟩
  let probe := fun arg res =>
    (Adapter.determineBy? s [] (Adapter.observe s.body ⟨[none, arg], res⟩) default).isSome
  !probe (some x) none && !probe none (some y) && probe (some x) (some y)

#guard [Surface.Target.hol, .isabelle].all fun t => Id.run do
  let .ok d := Standard.linkSources t (use independent reorder) | return false
  let p : FamilyProfile := ⟨2, 2, [], .arr (.vector (.param 0) (.var 0))
    (.arr (.vector (.param 1) (.var 1)) Operands.tag)⟩
  return (Shallow.family? d.development ["Client", "mk"] p).isSome

-- Keep the ordinary element and both length slots in declared order.
-- The second size does not occur in the field or in the input vector.
private def slots (t : Surface.Target) : Bool := Id.run do
  let .ok d := Standard.linkSources t (use payload forwarded) | return false
  let c : Core.TypeCtor := ⟨["Nodes"], "pack", 1, 2⟩
  let out : Ty 1 2 := .named c .var .param
  let p : FamilyProfile := ⟨1, 2, [], .arr (.vector (.param 0) (.var 0)) out⟩
  let result : Core.Ty 0 := .named c (Fin.cases 0 (fun _ => 19)) (fun _ => .bool)
  let a := Core.Ty.arr (Vector.vec .bool 0) result
  return (Shallow.family? d.development ["Client", "pass"] p).isSome &&
    (d.specialize name [0, 19] [.bool] a).isOk && !(d.specialize name [19, 0] [.bool] a).isOk &&
    !(d.specialize name [0] [.bool] a).isOk && !(d.specialize name [0, 19] [.nat] a).isOk

#guard [Surface.Target.hol, .isabelle].all slots

-- Check the actual input inferred across each arithmetic edge. Merely
-- accepting a function whose domain discarded the extra size would fail.
private def widths (t : Surface.Target) : Bool := Id.run do
  for (lib, size) in [(sum, 12), (shift, 6)] do
    let .ok d := Standard.linkSources t (use lib wrap) | return false
    let b : Core.Ty 0 := .named ⟨["Nodes"], "pack", 1, 2⟩ (Fin.cases 5 (fun _ => 7)) (fun _ => .nat)
    let admit := fun n => (d.specialize name [5, 7] [.nat] (.arr (Vector.vec .nat n) b)).isOk
    unless admit size && !admit 5 do return false
  return true

#guard [Surface.Target.hol, .isabelle].all widths

-- An include reexports the very same canonical key. Each subsequent
-- definition receives a fresh one. No type reveals the chosen position.
private def forwarding (t : Surface.Target) : Bool := Id.run do
  let lib := "val nth [`at`] : forall ''i 'a ''w. ''w >= ''i + 1 => vector 'a ''w -> 'a
let nth xs = xs.[''i]"
  let mid := "include import Nodes let pick xs = at xs"
  let client := "import View module V = View let same = V.at let mk v = V.pick v"
  let .ok d := Standard.linkSources t [("nodes.lem", lib), ("view.lem", mid), ("client.lem", client)]
    | return false
  let w := d.development.world
  let some f := w.familyAt ["Nodes", "nth"] | return false
  for k in [["View", "pick"], ["Client", "same"], ["Client", "mk"]] do
    let some g := w.familyAt k | return false
    unless (w.lookup k).isNone && decide (g.profile = f.profile) do return false
  let a := Core.Ty.arr (Vector.vec .bool 2) .bool
  let get := fun i => d.specialize name [i, 2] [.bool] a
  let .ok first := get 0 | return false
  let .ok second := get 1 | return false
  let hd := d.development.files.extension.types_eq.trans d.prepared.vectors.symm
  let _ := Vector.types d.prepared.types
  let xs := fun i : Fin 2 => i.val == 1
  return !(first.term.value (w.runtimeAt hd) Fin.elim0 xs) &&
    second.term.value (w.runtimeAt hd) Fin.elim0 xs && !(get 2).isOk &&
    !(d.specialize name [0, 1] [.bool] a).isOk

#guard [Surface.Target.hol, .isabelle].all forwarding

private def shadows (t : Surface.Target) : Bool := Id.run do
  let base := "val head : forall 'a ''n. ''n >= 1 => vector 'a ''n -> 'a let head v = v.[0]"
  let .ok d := Standard.linkSources t (use base "let head = true let pass = head assert ok : pass")
    | return false
  unless (d.development.world.familyAt ["Client","pass"]).isNone &&
    d.development.claims.map Elaboration.Claim.run == [true] do return false
  for code in ["let Nodes = false let pass = Nodes.head", "let pass head = head head",
      "let pass = head let bad = pass ([||] : vector bool 0)",
      "val pass : forall 'a ''n. vector 'a ''n -> 'a let pass = head",
      "val pass : vector bool 0 -> bool let pass = head"] do
    if (Standard.linkSources t (use base code)).isOk then return false
  let .ok fixed := Standard.linkSources t (use basic "val pass : vector bool 1 -> t3 1 let pass = E")
    | return false
  return (fixed.development.world.lookup ["Client", "pass"]).isSome &&
    !(Standard.linkSources t (use basic "val pass : vector bool 1 -> t3 2 let pass = E")).isOk &&
    !(Standard.linkSources t (use independent "let pass x x = keep x x")).isOk

#guard [Surface.Target.hol, .isabelle].all shadows

end Silmaril.Logic.Lem.Numeric.Indexed
