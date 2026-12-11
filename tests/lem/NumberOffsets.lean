module

import Silmaril.Logic.Lem.Pattern.Number.Examples.Defs
meta import Silmaril.Logic.Lem.Pattern.Number.Examples.Defs
import tests.lem.library.numbers.Logical
meta import tests.lem.library.numbers.Logical

/-! Read the three original Num imports and compare guarded offsets with pinned OCaml. -/

open Silmaril.Logic.Lem Core Elaboration Library.Numbers.FixedTypes

private def client := (Pattern.Number.Examples.sources.val[2]'(by decide +kernel)).source ++ "
let nested (v : int32 * bool) = match v with (x + 7, true) -> x | (z, _) -> z end
let zero (v : int32) = match v with x + 0 -> x end
let small (v : int32) = match v with x + 1 -> x | _ -> v end
"

private def read {t ss} (d : Standard.Linked t ss) (key : String) (a : Ty 0) :
    Check (@Val 0 (Library.Numbers.Rational.types d.prepared.types) Fin.elim0 a) := do
  let some v := Shallow.value? d.development ["Offset", key] ⟨0, a⟩
    | reject default ("missing typed offset export " ++ key)
  return cast (congrArg (fun D => @Val 0 D Fin.elim0 a) d.prepared.rationals.eq_types.symm) (v.apply Fin.elim0)

private def check (t : Surface.Target) (ss : Sources) : Check (List String) :=
  (Standard.linkSources t (ss ++ [("offset.lem", client)])
    (some Tests.Numbers.predicates) (some (Tests.Numbers.reals t))).bind fun d => do
  let priority : BitVec 32 → BitVec 32 ← read d "priority" (int32.arr int32)
  let nested : BitVec 32 × Bool → BitVec 32 ← read d "nested" ((int32.prod .bool).arr int32)
  let zero : BitVec 32 → BitVec 32 ← read d "zero" (int32.arr int32)
  let small : BitVec 32 → BitVec 32 ← read d "small" (int32.arr int32)
  unless small (-1#32) == -1#32 do reject default "small positive offset lost its signed guard"
  let xs := [BitVec.intMin 32, -1#32, BitVec.intMax 32] ++ (List.range 32).map (BitVec.ofNat 32)
  xs.mapM fun x => do
    let y := priority x
    unless y == Pattern.Number.Examples.ordered x do reject default "wrong priority"
    return s!"{x.toInt} {y.toInt} {(nested (x,false)).toInt} {(nested (x,true)).toInt} {(zero x).toInt}"

public def main (args : List String) : IO Unit := do
  let [lib, out] := args | throw (IO.userError "expected the Lem library and a temporary directory")
  IO.FS.writeFile (System.FilePath.mk out / "offset.lem") client
  let ss : Sources ← ["bool.lem", "basic_classes.lem", "num.lem"].mapM fun (name : String) => do
    return (name, ← IO.FS.readFile (System.FilePath.mk lib / name))
  for (t, name) in [(Surface.Target.hol, "hol"), (.isabelle, "isa")] do
    let lines ← IO.ofExcept ((check t ss).mapError toString)
    IO.FS.writeFile (System.FilePath.mk out / name) (String.intercalate "\n" lines ++ "\n")
