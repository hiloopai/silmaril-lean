module

public import Silmaril.Logic.Lem.Library.Word.Bodies.Padding
public import Silmaril.Logic.Lem.Library.Word.SequenceLogic
import Silmaril.Proofs.Logic.Lem.Library.Word.Bodies.Padding

/-! # Reading and shifting the allocated sequence at any width -/

public section
namespace Silmaril.Logic.Lem.Library.Word.Bodies

variable {base} (s : Representation.Shapes (Scalar.types base)) (t : Surface.Target)
  (x : BitSeq) (k : Nat) {n : Nat}

theorem pad_fixed : padStep s t (pad s t) = pad s t :=
  Proofs.pad_fixed s t

theorem pad_iff (f : Pad) : padStep s t f = f ↔ f = (fun n b l => BitSeq.boolList n ⟨none,b,l⟩) :=
  Proofs.pad_iff s t f

/-- The explicit count overrides the sequence length. The original prefix
is read without normalization. -/
theorem toList_eq : toList s t k (iso s x) = BitSeq.boolList k x :=
  Proofs.toList_eq s t k x

theorem toList_length : (toList s t k (iso s x)).length = k := by
  rw [toList_eq, BitSeq.length_boolList]

/-- Machine_word uses the opposite bit order and the cleaned prefix. -/
theorem toList_machine (h : x.len = some n) :
    (toList s t n (iso s x.clean)).reverse = toBl (BitSeq.machine n x) := by
  rw [toList_eq, BitSeq.machine_bitlist x h]

theorem shl_eq : shl s t (iso s x) k = iso s (x.shiftLeft k) :=
  Proofs.shl_eq s t k x

theorem shr_eq : shr s t (iso s x) k = iso s (x.shiftLogical k) :=
  Proofs.shr_eq s t k x

theorem shl_machine_iff (h : x.len = some n) (pos : 0 < n) :
    BitSeq.machine n ((iso s).symm (shl s t (iso s x) k)) = Shift.left.run (BitSeq.machine n x) k ↔
      (Shift.left.run (BitSeq.machine n x) k).msb = x.sign := by
  rw [shl_eq, Equiv.symm_apply_apply, BitSeq.shiftLeft_iff x k h pos]

theorem shr_machine_iff (h : x.len = some n) :
    BitSeq.machine n ((iso s).symm (shr s t (iso s x) k)) = Shift.right.run (BitSeq.machine n x) k ↔
      x.sign = false ∨ k ≤ 1 ∨ n ≤ 1 := by
  rw [shr_eq, Equiv.symm_apply_apply, BitSeq.shiftLogical_iff x k h]

end Silmaril.Logic.Lem.Library.Word.Bodies
