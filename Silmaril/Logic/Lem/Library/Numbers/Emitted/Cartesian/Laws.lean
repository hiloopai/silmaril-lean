module

public import Silmaril.Logic.Lem.Library.Numbers.Emitted.Cartesian.Thms
public import Silmaril.Logic.Lem.Library.Numbers.Powers.Thms
public import Silmaril.Logic.Lem.Library.Numbers.Conversions.Thms

/-! # Equations characterizing the signed casts and ordinary HOL4 word functions

Use the two scalar bijections and the numbering of Cartesian bits to
express the laws on all inputs. The stock HOL4 replay checks the power,
magnitude, conversion and signed resizing equations separately.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Numbers.Emitted.Cartesian
open HOL4.FromLem.Word
open Arithmetic Standard.VerifiedTargets.Emitted
variable {O : HOL4.TypeOps} {B : Scalars O} {H : HOL4.Families O} {S : HOL4.Signature (ops O)}

private theorem apply_iff {α α' β β'} (e : α ≃ α') (f : β ≃ β') (g : α' → β') (h : α → β) :
    g = Equiv.arrowCongr e f h ↔ ∀ x, g (e x) = f (h x) := by
  rw [funext_iff,e.surjective.forall]
  simp only [Equiv.arrowCongr_apply,Function.comp_apply,Equiv.symm_apply_apply]

def widen : Input :=
  ⟨opRef (Fixed.casts false)[0], .arr .w32 .w64⟩

def narrow : Input :=
  ⟨opRef (Fixed.casts false)[1], .arr .w64 .w32⟩

private theorem cast_iff (k l : Nat) (f : Vector H k → Vector H l) :
    f = Equiv.arrowCongr (equiv H k) (equiv H l) (BitVec.signExtend (2 ^ l)) ↔ Signed.Law H k l f := by
  rw [Signed.law_iff, apply_iff]; rfl

variable (A : Carriers B H) (m : Meaning H)

theorem widen_iff (x : Declaration B S widen) :
    x.Law A m ↔ Signed.Law H 5 6 (x.term.closed ((kernel m).restrict S)) :=
  cast_iff (H := H) 5 6 (x.term.closed ((kernel m).restrict S))

theorem narrow_iff (x : Declaration B S narrow) :
    x.Law A m ↔ Signed.Law H 6 5 (x.term.closed ((kernel m).restrict S)) :=
  cast_iff (H := H) 6 5 (x.term.closed ((kernel m).restrict S))

def power32 : Input :=
  ⟨opRef ⟨"lem_num","int32Pow",power FixedTypes.int32,@BitVec.pow 32⟩, .arr .w32 (.arr .nat .w32)⟩

def abs32 : Input :=
  ⟨opRef ⟨"lem_num","int32Abs",FixedTypes.int32.arr FixedTypes.int32,@BitVec.abs 32⟩, .arr .w32 .w32⟩

def from32 (fromInt : Bool) : Input :=
  let name := if fromInt then "int32FromInt" else "int32FromInteger"
  ⟨opRef ⟨"lem_num",name,Z.arr FixedTypes.int32,BitVec.ofInt 32⟩, .arr .int .w32⟩

def power64 : Input :=
  ⟨opRef ⟨"lem_num","int64Pow",power FixedTypes.int64,@BitVec.pow 64⟩, .arr .w64 (.arr .nat .w64)⟩

def abs64 : Input :=
  ⟨opRef ⟨"lem_num","int64Abs",FixedTypes.int64.arr FixedTypes.int64,@BitVec.abs 64⟩, .arr .w64 .w64⟩

def from64 (fromInt : Bool) : Input :=
  let name := if fromInt then "int64FromInt" else "int64FromInteger"
  ⟨opRef ⟨"lem_num",name,Z.arr FixedTypes.int64,BitVec.ofInt 64⟩, .arr .int .w64⟩

def PowerLaw (k : Nat) (f : Vector H k → HOL4.Value (families H) (Shape.nat.ty B) → Vector H k) : Prop :=
  ∀ x n, f (bits H k x) (A.num n) = bits H k (BitVec.ofNat _ (x.toNat ^ n))

private theorem pow_iff (k : Nat) (f : Vector H k → HOL4.Value (families H) (Shape.nat.ty B) → Vector H k) :
    f = Equiv.arrowCongr (equiv H k) (Equiv.arrowCongr A.num (equiv H k)) BitVec.pow ↔ PowerLaw A k f := by
  rw [apply_iff]
  simp only [apply_iff, Powers.word_eq]; rfl

def AbsLaw (k : Nat) (f : Vector H k → Vector H k) : Prop :=
  ∀ x, f (bits H k x) = bits H k (BitVec.ofNat _ x.toInt.natAbs)

private theorem abs_iff (k : Nat) (f : Vector H k → Vector H k) :
    f = Equiv.arrowCongr (equiv H k) (equiv H k) BitVec.abs ↔ AbsLaw k f := by
  rw [apply_iff]
  simp only [Conversions.abs_value]; rfl

def MagnitudeLaw (k : Nat) (f : HOL4.Value (families H) (Shape.int.ty B) → Vector H k) : Prop :=
  ∀ i, f (A.int i) = bits H k (if i < 0 then -BitVec.ofNat _ i.natAbs else BitVec.ofNat _ i.natAbs)

private theorem from_iff (k : Nat) (f : HOL4.Value (families H) (Shape.int.ty B) → Vector H k) :
    f = Equiv.arrowCongr A.int (equiv H k) (BitVec.ofInt _) ↔ MagnitudeLaw A k f := by
  rw [apply_iff]
  simp only [MagnitudeLaw, signedMagnitude]; rfl

theorem power32_iff (d : Declaration B S power32) :
    d.Law A m ↔ PowerLaw A 5 (d.term.closed ((kernel m).restrict S)) :=
  pow_iff A 5 (d.term.closed ((kernel m).restrict S))

theorem abs32_iff (d : Declaration B S abs32) :
    d.Law A m ↔ AbsLaw (H := H) 5 (d.term.closed ((kernel m).restrict S)) :=
  abs_iff (H := H) 5 (d.term.closed ((kernel m).restrict S))

theorem from32_iff {fromInt} (d : Declaration B S (from32 fromInt)) :
    d.Law A m ↔ MagnitudeLaw A 5 (d.term.closed ((kernel m).restrict S)) :=
  from_iff A 5 (d.term.closed ((kernel m).restrict S))

theorem power64_iff (d : Declaration B S power64) :
    d.Law A m ↔ PowerLaw A 6 (d.term.closed ((kernel m).restrict S)) :=
  pow_iff A 6 (d.term.closed ((kernel m).restrict S))

theorem abs64_iff (d : Declaration B S abs64) :
    d.Law A m ↔ AbsLaw (H := H) 6 (d.term.closed ((kernel m).restrict S)) :=
  abs_iff (H := H) 6 (d.term.closed ((kernel m).restrict S))

theorem from64_iff {fromInt} (d : Declaration B S (from64 fromInt)) :
    d.Law A m ↔ MagnitudeLaw A 6 (d.term.closed ((kernel m).restrict S)) :=
  from_iff A 6 (d.term.closed ((kernel m).restrict S))

end Silmaril.Logic.Lem.Library.Numbers.Emitted.Cartesian
