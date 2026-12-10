module

public import Silmaril.Logic.Lem.Library.Numbers.Integral
public import Silmaril.Logic.Lem.Library.Numbers.FixedTypes

/-! # Fixed-width integers on the two prover targets -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Numbers
open Core

open FixedTypes (int32 int64)

abbrev types := FixedTypes.types
abbrev Realizes (D : TypeModel) := Scalar.Realizes D ∧ FixedTypes.Realizes D

theorem realizes_types (base : TypeModel) : Realizes (types base) :=
  ⟨Scalar.realizes_types _, FixedTypes.realizes_types base⟩

theorem Realizes.eq_types {D : TypeModel} (h : Realizes D) : types D = D :=
  h.2.eq_types h.1

abbrev comparison (a : Ty 0) := Ty.arr a (.arr a .bool)

/-- Use signed ordering and unsigned division, even for negative
two's-complement operands. Preserve the ordinary Isabelle greater-than
definitions and the ordinary HOL power definitions. -/
def wordOps (p : Profile) (base : TypeModel) (n : Nat) (a : Ty 0)
    (repr : @Val _ (types base) Fin.elim0 a = BitVec n) : List (Op (types base)) :=
  let pre := "int" ++ toString n
  let get := cast repr
  let put := cast repr.symm
  let binaryOp (tag : String) (f : BitVec n → BitVec n → BitVec n) : Op (types base) :=
    ⟨"Num", pre ++ tag, binary a, fun x y => put (f (get x) (get y))⟩
  let cmp (o : Scalar.Comparison) : Op (types base) :=
    ⟨"Num", pre ++ o.suffix, comparison a, fun x y => o.eval (get x).toInt (get y).toInt⟩
  [⟨"Num", pre ++ "FromNumeral", .arr Scalar.numeral a, fun k => put (BitVec.ofNat n k)⟩,
   ⟨"Num", pre ++ "FromNat", .arr .nat a, fun k => put (BitVec.ofNat n k)⟩,
   ⟨"Num", pre ++ "FromNatural", .arr Scalar.natural a, fun k => put (BitVec.ofNat n k)⟩,
   ⟨"Num", "integerFromInt" ++ toString n, .arr a Scalar.integer, fun x => (get x).toInt⟩,
   ⟨"Num", pre ++ "Negate", .arr a a, fun x => put (-(get x))⟩,
   binaryOp "Div" BitVec.udiv, binaryOp "Mod" BitVec.umod, cmp .lt, cmp .le] ++
  [Scalar.Arithmetic.add, .minus, .mult].map (fun o => binaryOp o.suffix o.eval) ++
  match p with
  | .hol .. => [cmp .gt, cmp .ge]
  | .isabelle => [⟨"Num", pre ++ "Pow", power a, fun x k => put ((get x).pow k)⟩]

def words (p : Profile) (base : TypeModel) :=
  wordOps p base 32 int32 rfl ++ wordOps p base 64 int64 rfl

end Silmaril.Logic.Lem.Library.Numbers
