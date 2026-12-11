module

public import Silmaril.Logic.Lem.Library.Word.Bodies.PaddingLaws
public import Silmaril.Logic.Lem.Library.Word.Bodies.ArithmeticLaws
public import Silmaril.Logic.Lem.Library.Word.Bodies.Compiled
public import Silmaril.Logic.Lem.Library.Word.Bodies.View
public import Silmaril.Logic.Lem.Library.Word.SequenceLogic
import Silmaril.Proofs.Logic.Lem.Library.Word.Bodies.Sequence

/-! # All-input equations for the compiled Word bodies

The only model parameter is the allocation of Maybe and BitSeq on the
scalar carriers. The equations cover raw and unbounded sequences as well
as every width, including zero.
-/

public section
namespace Silmaril.Logic.Lem.Library.Word.Bodies
open Compiled

variable {base} (s : Representation.Shapes (Scalar.types base)) (t : Surface.Target)
  (x : BitSeq)

theorem invert_eq : bitSeqNot s t (iso s x) = iso s x.complement :=
  Proofs.invert_eq s t x

theorem clean_eq : cleanBitSeq s t (iso s x) = iso s x.clean :=
  Proofs.clean_eq s t x

theorem shift_eq (n : Nat) : bitSeqArithmeticShiftRight s t (iso s x) n = iso s (x.shiftArithmetic n) :=
  Proofs.shift_eq s t x n

theorem from_eq (bs : List Bool) :
    bitSeqFromBoolList s t bs = option s seq ((BitSeq.fromBoolList bs).map (iso s)) :=
  Proofs.from_eq s t bs

/-- The release tests the Nothing tag against List.null. -/
theorem from_nothing (bs : List Bool) :
    bitSeqFromBoolList s t bs = option s seq none ↔ bs = [] := by
  rw [from_eq, (option s seq).injective.eq_iff]
  simp [BitSeq.fromBoolList_none]

/-- Reading at the original length recovers even redundant sign bits. -/
theorem list_roundtrip (bs : List Bool) (h : bs ≠ []) :
    ((option s seq).symm (bitSeqFromBoolList s t bs)).map (toList s t bs.length) = some bs := by
  rw [from_eq, Equiv.symm_apply_apply]
  induction bs using List.reverseRecOn <;> simp_all [BitSeq.fromBoolList, toList_eq, BitSeq.boolList]

theorem resize_eq (l : Option Nat) :
    resizeBitSeq s t (option s .nat l) (iso s x) = iso s (BitSeq.resize l x) :=
  Proofs.resize_eq s t x l

theorem resize_zero : resizeBitSeq s t (option s .nat (some (0 : Nat))) (iso s x) = iso s x.clean := by
  erw [resize_eq, BitSeq.resize_zero]

theorem resize_finite {n : Nat} (pos : 0 < n) :
    let y := (iso s).symm (resizeBitSeq s t (option s .nat (some n)) (iso s x))
    y.len = some n ∧ y.toInteger = (BitVec.ofInt n x.toInteger).toInt := by
  erw [resize_eq, Equiv.symm_apply_apply]; exact BitSeq.resize_value x pos

theorem shift_machine {n : Nat} (len : x.len = some n) (k : Nat) :
    ((iso s).symm (bitSeqArithmeticShiftRight s t (iso s x) k)).machine n =
      Shift.arithmetic.run (x.machine n) k := by
  rw [shift_eq, Equiv.symm_apply_apply]; exact BitSeq.shiftArithmetic_machine x k len

end Silmaril.Logic.Lem.Library.Word.Bodies
