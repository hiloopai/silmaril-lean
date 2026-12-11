module

public import Silmaril.Logic.HOL4.FromLem.Word.Defs
import Silmaril.Proofs.Logic.HOL4.FromLem.Word

@[expose] public section

/-! # A bijective representation of Standard words -/

namespace Silmaril.Logic.HOL4.FromLem.Word

open Lem Lem.Library.Numbers

variable {O : TypeOps} (H : Families O)

theorem bits_injective (k : Nat) : Function.Injective (bits H k) :=
  Proofs.Logic.HOL4.FromLem.Word.bits_injective H k

theorem bits_fromBits (k : Nat) (y : Value (families H) (wordTy O k)) : bits H k (fromBits H k y) = y :=
  Proofs.Logic.HOL4.FromLem.Word.bits_fromBits H k y

def equiv (k : Nat) : BitVec (2 ^ k) ≃ Value (families H) (wordTy O k) where
  toFun := bits H k
  invFun := fromBits H k
  left_inv x := bits_injective H k (bits_fromBits H k (bits H k x))
  right_inv := bits_fromBits H k

variable {ss : Elaboration.Sources} (d : Lem.Standard.Linked .hol ss)
variable (δ : Core.TyEnv 0)

theorem carrier (w : Width) :
    @Core.Val _ d.development.world.types δ w.ty = BitVec (2 ^ w.level) :=
  Proofs.Logic.HOL4.FromLem.Word.carrier d δ w

/-- The Standard carrier and all elements of the native finite word type correspond. -/
def encode (w : Width) :
    @Core.Val _ d.development.world.types δ w.ty ≃ Value (families H) (wordTy O w.level) :=
  (Equiv.cast (carrier d δ w)).trans (equiv H w.level)

end Silmaril.Logic.HOL4.FromLem.Word
