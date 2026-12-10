module

public import Silmaril.X86.Intrinsics.AES.Defs

public section

namespace Silmaril.Proofs.X86.Intrinsics.AES

open Silmaril.X86.Intrinsics.AES

theorem subByte_inverse (inv : Bool) (x : UInt8) : subByte (!inv) (subByte inv x) = x := by
  have h : ∀ i : Fin 256, subByte (!inv) (subByte inv (UInt8.ofNat i.val)) = UInt8.ofNat i.val := by
    cases inv <;> decide +kernel
  rw [← UInt8.ofNat_toNat (x := x)]
  exact h x.toFin

theorem last_inverse (inv : Bool) (s k : State) :
    roundSpec (!inv) true (addKey (roundSpec inv true s k) k) (fun _ => 0) = s := by
  have h : ∀ i : Fin 16, shiftIndex inv (shiftIndex (!inv) i) = i := by
    cases inv <;> decide +kernel
  funext i
  simp [roundSpec, addKey, UInt8.xor_assoc, h, subByte_inverse]

end Silmaril.Proofs.X86.Intrinsics.AES
