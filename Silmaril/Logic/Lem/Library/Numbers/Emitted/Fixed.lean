module

public import Silmaril.Logic.Lem.Library.Numbers.Emitted.Defs
public import Silmaril.Logic.Lem.Library.Numbers.Conversions.Source.Defs

/-! # Native operations observed at Num's two fixed widths

The key and the instantiated type identify the operation. In
particular Isabelle's signed projection into an integer and its
signed casts to words have the same kernel name.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Numbers.Emitted.Fixed
open Core FixedTypes

def ops (isa : Bool) (w : Nat) (a : Ty 0) (repr : @Val 0 Native.D Fin.elim0 a = BitVec w) :
    List (Op Native.D) :=
  let pre := "int" ++ toString w
  let get := cast repr
  let put := cast repr.symm
  let pair := fun thy name ithy iname (ty : Ty 0) (v : @Val 0 Native.D Fin.elim0 ty) =>
    if isa then (⟨ithy,iname,ty,v⟩ : Op Native.D) else ⟨thy,name,ty,v⟩
  let bin := fun name thy iname (f : BitVec w → BitVec w → BitVec w) =>
    pair "words" name thy iname (binary a) (fun x y => put (f (get x) (get y)))
  let fromInt : Int → @Val 0 Native.D Fin.elim0 a := fun i => put (BitVec.ofInt w i)
  [bin "word_add" "Groups" "plus_class.plus" (· + ·),
   bin "word_sub" "Groups" "minus_class.minus" (· - ·),
   bin "word_mul" "Groups" "times_class.times" (· * ·),
   bin "word_div" "Rings" "divide_class.divide" BitVec.udiv,
   bin "word_mod" "Rings" "modulo_class.modulo" BitVec.umod,
   pair "words" "word_2comp" "Groups" "uminus_class.uminus" (a.arr a) (fun x => put (-(get x))),
   pair "lem_num" (pre ++ "Pow") "Power" "power_class.power" (power a) (fun x n => put ((get x).pow n)),
   pair "lem_num" (pre ++ "Abs") "Lem_num" (pre ++ "Abs") (a.arr a) (fun x => put (get x).abs),
   pair "lem_num" (pre ++ "FromInteger") "Int" "ring_1_class.of_int" (Z.arr a) fromInt,
   pair "lem" "w2int" "Word" "ring_1_class.signed" (a.arr Z) (fun x => (get x).toInt)] ++
  if isa then
    [⟨"HOL", "If", .arr .bool (binary a), fun (b : Bool) x y => if b then x else y⟩]
  else
    [⟨"words", "n2w", .arr .nat a, fun n => put (BitVec.ofNat w n)⟩,
     ⟨"words", "word_smin", binary a, fun x y => if (get x).toInt ≤ (get y).toInt then x else y⟩,
     ⟨"words", "word_smax", binary a, fun x y => if (get y).toInt ≤ (get x).toInt then x else y⟩,
     ⟨"lem_num", pre ++ "FromInt", Z.arr a, fromInt⟩]

def casts (isa : Bool) : List (Op Native.D) :=
  let thy := if isa then "Word" else "words"
  let name := if isa then "ring_1_class.signed" else "sw2sw"
  [⟨thy,name,int32.arr int64,Conversions.Source.widen.value⟩,
   ⟨thy,name,int64.arr int32,Conversions.Source.narrow.value⟩]

def operations (isa : Bool) :=
  ops isa 32 int32 rfl ++ ops isa 64 int64 rfl ++ casts isa

end Silmaril.Logic.Lem.Library.Numbers.Emitted.Fixed
