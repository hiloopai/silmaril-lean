module

public import Silmaril.X86.Intrinsics.AES.Defs
import Silmaril.Proofs.X86.Intrinsics.AES.Inverse

public section

namespace Silmaril.Proofs.X86.Intrinsics.AES

open Silmaril.X86.Intrinsics.AES

-- The reduction polynomial contributes bits 0, 1, 3 and 4 on overflow.
private def polynomial (x : UInt8) : UInt8 :=
  let hi := x >>> 7
  (x <<< 1) ^^^ hi ^^^ (hi <<< 1) ^^^ (hi <<< 3) ^^^ (hi <<< 4)

private theorem twice_eq (x : UInt8) : twice x = polynomial x := by
  have h : ∀ i : Fin 256, twice (UInt8.ofNat i.val) = polynomial (UInt8.ofNat i.val) :=
    by decide +kernel
  rw [← UInt8.ofNat_toNat (x := x)]
  exact h x.toFin

private theorem linear (a b : UInt8) : twice (a ^^^ b) = twice a ^^^ twice b := by
  simp only [twice_eq, polynomial, UInt8.shiftRight_xor, UInt8.shiftLeft_xor]
  ac_rfl

theorem mix_addKey (inv : Bool) (s k : State) :
    mix inv (addKey s k) = addKey (mix inv s) (mix inv k) := by
  funext i
  cases inv <;> simp only [mix, mixRow, addKey, Bool.false_eq_true, ↓reduceIte, linear] <;> ac_rfl

-- Distribute the powers of X, then cancel equal terms over characteristic two.
private theorem row_inverse (inv : Bool) (a b c d : UInt8) :
    mixRow (!inv) (mixRow inv a b c d) (mixRow inv b c d a)
      (mixRow inv c d a b) (mixRow inv d a b c) = a := by
  cases inv <;> simp only [mixRow, Bool.not_false, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, linear] <;> ac_nf <;> simp

private theorem column_zero (i : Fin 16) : columnIndex i 0 = i := by
  apply Fin.ext
  simp only [columnIndex, Fin.val_ofNat]
  omega

private theorem column_rotate (i : Fin 16) (m n : Nat) :
    columnIndex (columnIndex i m) n = columnIndex i ((m+n) % 4) := by
  apply Fin.ext
  simp only [columnIndex, Fin.val_ofNat]
  omega

theorem mix_inverse (inv : Bool) (s : State) : mix (!inv) (mix inv s) = s := by
  funext i
  simp only [mix, column_rotate, Nat.reduceAdd, Nat.reduceMod, column_zero, row_inverse]

private theorem removeKey (s k : State) : addKey (addKey s k) k = s := by
  funext i
  simp [addKey, UInt8.xor_assoc]

theorem middle_inverse (inv : Bool) (s k : State) :
    roundSpec (!inv) true (mix (!inv) (addKey (roundSpec inv false s k) k)) (fun _ => 0) = s := by
  have h := last_inverse inv s k
  simp only [roundSpec, Bool.false_eq_true, ↓reduceIte, removeKey, mix_inverse] at h ⊢
  exact h

end Silmaril.Proofs.X86.Intrinsics.AES
