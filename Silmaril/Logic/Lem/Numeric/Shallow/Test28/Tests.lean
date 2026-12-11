module

import Silmaril.Logic.Lem.Numeric.Shallow.Test28.Thms
meta import Silmaril.Logic.Lem.Numeric.Shallow.Test28.Defs
import Silmaril.Logic.Lem.Numeric.Adapter.Constrained.Tests
meta import Silmaril.Logic.Lem.Numeric.Adapter.Constrained.Tests

/-! # Segment order, instance resolution and rejection through the common linker -/

namespace Silmaril.Logic.Lem.Numeric.Test28
open Elaboration (Sources)

public def projections := "let left [| x y |] = x
let right [| x y |] = y
let middle [| x y z |] = y"

private def select (x : String) : Surface.Path := ⟨⟨default, "Select"⟩, [⟨default, x⟩]⟩

private def segments (t : Surface.Target) : Bool := Id.run do
  let .ok d := Standard.linkSources t (("select.lem", projections) :: sources) | return false
  let M := d.development.world.runtimeAt (d.development.files.extension.types_eq.trans d.prepared.vectors.symm)
  let input : Core.Ty 0 := Vector.vec .nat 5
  for l in List.range 6 do
    let r := 5 - l
    let .ok f := d.specialize name [r, l] [.nat] (.arr input .nat) | return false
    let n : Nat := @Core.Term.value _ (Vector.types d.prepared.types) _ _ M f.term Fin.elim0 Fin.val
    unless n == 1 do return false
    let .ok x := d.specialize (select "left") [r, l] [.nat] (.arr input (Vector.vec .nat l)) | return false
    let .ok y := d.specialize (select "right") [r, l] [.nat] (.arr input (Vector.vec .nat r)) | return false
    let xs : Fin l → Nat := @Core.Term.value _ (Vector.types d.prepared.types) _ _ M x.term Fin.elim0 Fin.val
    let ys : Fin r → Nat := @Core.Term.value _ (Vector.types d.prepared.types) _ _ M y.term Fin.elim0 Fin.val
    unless List.ofFn xs ++ List.ofFn ys == List.range 5 do return false
  let .ok z := d.specialize (select "middle") [2, 2, 1] [.nat] (.arr input (Vector.vec .nat 2)) | return false
  let zs : Fin 2 → Nat := @Core.Term.value _ (Vector.types d.prepared.types) _ _ M z.term Fin.elim0 Fin.val
  return List.ofFn zs == [1, 2] && !(d.specialize name [5] [.nat] (.arr input .nat)).isOk &&
    !(d.specialize name [3, 3] [.nat] (.arr input .nat)).isOk

private def clientEq := "open import Basic_classes Pervasives_extra
val rank : forall 'a ''n. Eq 'a; ''n >= 1 => vector 'a ''n -> 'a -> nat
let rank v x = if v.[0] = x then 0x19 else 7"

private def qualified (t : Surface.Target) : Bool := Id.run do
  let [bool, eq, inst] := Adapter.Constrained.Tests.extracts | return false
  let lib := [("bool.lem", bool), ("basic_classes.lem", "open import Bool\n" ++ eq ++ "\n" ++ inst)]
  let .ok d := Standard.linkSources t (sources ++ lib ++ [("select.lem", clientEq)]) | return false
  let M := d.development.world.runtimeAt (d.development.files.extension.types_eq.trans d.prepared.vectors.symm)
  let ty : Nat → Core.Ty 0 := fun n => Core.Ty.arr (Vector.vec .bool n) (.arr .bool .nat)
  let .ok u := d.specializeQualified (select "rank") [1] [.bool] (ty 1) | return false
  let f : Bool → Nat := @Core.Term.value _ (Vector.types d.prepared.types) _ _ M u.term Fin.elim0 (fun _ => true)
  return f true == 25 && f false == 7 &&
    !(d.specializeQualified (select "rank") [0] [.bool] (ty 0)).isOk

private def reason (t : Surface.Target) (ss : Sources) :=
  match Standard.linkSources t ss with
  | .error d => d.message
  | .ok _ => "accepted"

private def bad (t : Surface.Target) : List String :=
  let missing := sources.map fun (file, text) =>
    (file, if file == "num.lem" then (text.splitOn "instance").headD "" else text)
  [reason t missing, reason t [("test.lem", "let test28 [| x y |] = (1:nat)")]] ++
    ["open import Basic_pats let n : nat = test28 [|true;false|]",
     "let duplicate [| x x |] = x",
     "let unbounded [| x y |] = x.[0]",
     "open import Num let noHint [| x y |] = 7",
     "open import Num val bad : forall 'a ''n. vector 'a ''n -> 'a let bad _ = 1",
     "open import Num val bad : forall ''n. vector bool ''n -> vector bool ''n let bad _ = 0b010"
    ].map (fun code => reason t (sources ++ [("test.lem", code)]))

private def determined := projections ++ "
let tail [| _ xs |] = xs
let endItem [| pre [|x|] |] = x
let front : vector bool 1 = left [|true;false|]
let back : vector bool 1 = right [|true;false|]
let other : vector bool 1 = tail [|false;true|]
assert a : front.[0]
assert b : back.[0]
assert c : other.[0]
assert d : endItem [|true;true;false|]"

private def found (t : Surface.Target) := (Standard.linkSources t [("select.lem", determined)]).map
  fun d => d.development.claims.map Elaboration.Claim.run

#guard [Surface.Target.hol, .isabelle].all fun t =>
  segments t && qualified t && (found t).toOption == some [true, false, true, false] &&
  bad t == ["missing Num.Numeral instance or exhausted search",
    "Num.Numeral and its fromNumeral method are required", "undetermined or inconsistent numeric instance",
    "duplicate parameter", "unproved strict index bound", "numeric literal needs a determined type",
    "Num.Numeral cannot be abstracted", "size-dependent numeral carrier"]

end Silmaril.Logic.Lem.Numeric.Test28
