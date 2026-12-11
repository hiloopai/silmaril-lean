module

public import Silmaril.Logic.Lem.Library.Numbers.Emitted.Cartesian.Thms

/-! # Characterize the two imported sw2sw instances by output bits -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Numbers.Emitted.Cartesian
open HOL4.FromLem.Word
open Arithmetic Standard.VerifiedTargets.Emitted
variable {O : HOL4.TypeOps} {B : Scalars O} {H : HOL4.Families O} {S : HOL4.Signature (ops O)}

def widen : Input :=
  ⟨(Ground.ref (@Op.ty Native.D) (Fixed.casts false)[0]).map Core.Hom.right, .arr .w32 .w64⟩

def narrow : Input :=
  ⟨(Ground.ref (@Op.ty Native.D) (Fixed.casts false)[1]).map Core.Hom.right, .arr .w64 .w32⟩

private theorem cast_iff (k l : Nat) (f : Vector H k → Vector H l) :
    f = Equiv.arrowCongr (equiv H k) (equiv H l) (BitVec.signExtend (2 ^ l)) ↔ Signed.Law H k l f := by
  rw [Signed.law_iff, funext_iff, (equiv H k).surjective.forall]
  simp only [Equiv.arrowCongr_apply, Function.comp_apply, Equiv.symm_apply_apply]; rfl

variable (A : Carriers B H) (m : Meaning H)

theorem widen_iff (x : Declaration B S widen) :
    x.Law A m ↔ Signed.Law H 5 6 (x.term.closed ((kernel m).restrict S)) :=
  cast_iff (H := H) 5 6 (x.term.closed ((kernel m).restrict S))

theorem narrow_iff (x : Declaration B S narrow) :
    x.Law A m ↔ Signed.Law H 6 5 (x.term.closed ((kernel m).restrict S)) :=
  cast_iff (H := H) 6 5 (x.term.closed ((kernel m).restrict S))

end Silmaril.Logic.Lem.Library.Numbers.Emitted.Cartesian
