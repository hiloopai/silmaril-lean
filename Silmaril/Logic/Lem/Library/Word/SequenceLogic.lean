module

public import Mathlib.Logic.Equiv.Defs
public import Silmaril.Logic.Lem.Library.Word.SequenceOps
public import Silmaril.Logic.Lem.Library.Word.Laws
import Silmaril.Proofs.Logic.Lem.Library.Word.SequenceLogic

/-! # Comparing the Word.bitSequence equations with machine words -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.BitSeq
variable {n : Nat}

theorem clean_eq_iff (x y : BitSeq) :
    x.clean = y.clean ↔ x.len = y.len ∧ x.toInteger = y.toInteger :=
  Proofs.clean_eq_iff x y

theorem machine_exact (x : BitSeq) (len : x.len = some n) (pos : 0 < n) :
    (machine n x).toInt = x.toInteger :=
  Proofs.machine_exact x len pos

theorem sequence_roundtrip (x : BitSeq) (len : x.len = some n) (pos : 0 < n) :
    (fromInteger (some n) (machine n x).toInt).clean = x.clean :=
  Proofs.sequence_roundtrip x len pos

abbrev Canonical (l : Option Nat) := {x : BitSeq // x.len = l ∧ x.clean = x}

def machineEquiv (pos : 0 < n) : Canonical (some n) ≃ BitVec n where
  toFun x := machine n x.val
  invFun z := ⟨(fromInteger (some n) z.toInt).clean, (fromInteger_finite _ pos).1, clean_twice _⟩
  left_inv x := Subtype.ext ((sequence_roundtrip x.val x.2.1 pos).trans x.2.2)
  right_inv z := by simp only [machine, clean_value, machine_roundtrip pos]

def integerEquiv : Canonical none ≃ Int where
  toFun x := x.val.toInteger
  invFun z := ⟨(fromInteger none z).clean, rfl, clean_twice _⟩
  left_inv x := Subtype.ext (((clean_eq_iff _ _).mpr ⟨x.2.1.symm, fromInteger_unbounded _⟩).trans x.2.2)
  right_inv z := (clean_value _).trans (fromInteger_unbounded z)

/-- At length zero the canonical prefix is empty and the explicit sign survives. -/
def zeroEquiv : Canonical (some 0) ≃ Bool where
  toFun x := x.val.sign
  invFun s := ⟨⟨some 0, s, []⟩, rfl, rfl⟩
  left_inv x := by
    apply Subtype.ext
    simpa [clean, prefixBits, trim, x.2.1] using x.2.2
  right_inv _ := rfl

theorem machine_sign (x : BitSeq) (len : x.len = some n) (pos : 0 < n) :
    (machine n x).msb = x.sign := Proofs.machine_sign x len pos

theorem machine_bitlist (x : BitSeq) (len : x.len = some n) :
    toBl (machine n x) = (boolList n x.clean).reverse := Proofs.machine_bitlist x len

/-- Both inputs can have arbitrary lengths, including infinite length.
Observe the sign-extended result at any common width. -/
theorem combine_machine (op : LogicOp) (x y : BitSeq) (n : Nat) :
    machine n (combine (logical op) x y) = op.run (machine n x) (machine n y) :=
  Proofs.combine_machine op x y n

theorem complement_machine (x : BitSeq) (n : Nat) :
    machine n (complement x) = ~~~(machine n x) :=
  Proofs.complement_machine x n

theorem setBit_machine (x : BitSeq) (len : x.len = some n) (i : Nat) (b : Bool) :
    machine n (setBit x i b) =
      if i < n-1 ∧ x.low ≠ [] then Word.setBit (machine n x) i b else machine n x :=
  Proofs.setBit_machine x len i b

theorem shiftArithmetic_machine (x : BitSeq) (k : Nat) (len : x.len = some n) :
    machine n (shiftArithmetic x k) = Shift.arithmetic.run (machine n x) k :=
  Proofs.shiftArithmetic_machine x k len

theorem shiftLeft_machine (x : BitSeq) (k : Nat) (len : x.len = some n) :
    machine n (shiftLeft x k) = Word.setBit (Shift.left.run (machine n x) k) (n-1) x.sign :=
  Proofs.shiftLeft_machine x k len

theorem shiftLeft_iff (x : BitSeq) (k : Nat) (len : x.len = some n) (pos : 0 < n) :
    machine n (shiftLeft x k) = Shift.left.run (machine n x) k ↔
      (Shift.left.run (machine n x) k).msb = x.sign :=
  Proofs.shiftLeft_iff x k len pos

theorem shiftLogical_machine (x : BitSeq) (k : Nat) (len : x.len = some n) (hk : k ≠ 0) :
    machine n (shiftLogical x k) = Word.setBit (Shift.arithmetic.run (machine n x) k) (n-1) false :=
  Proofs.shiftLogical_machine x k len hk

theorem shiftLogical_iff (x : BitSeq) (k : Nat) (len : x.len = some n) :
    machine n (shiftLogical x k) = Shift.right.run (machine n x) k ↔
      x.sign = false ∨ k ≤ 1 ∨ n ≤ 1 :=
  Proofs.shiftLogical_iff x k len

end Silmaril.Logic.Lem.Library.Word.BitSeq
