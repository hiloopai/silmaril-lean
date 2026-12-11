module

public import Silmaril.Logic.Lem.Library.Word.Bodies.Arithmetic
public import Silmaril.Logic.Lem.Library.Word.Bodies.Conversions
public import Silmaril.Logic.Lem.Library.Word.SequenceOps
import Silmaril.Proofs.Logic.Lem.Library.Word.Bodies.Arithmetic

/-! # Arithmetic on arbitrary pairs of raw signed sequences -/

public section
namespace Silmaril.Logic.Lem.Library.Word.Bodies
variable {base} (s : Representation.Shapes (Scalar.types base)) (t : Surface.Target)

theorem unary_eq (f : Int → Int) (x : BitSeq) :
    unary s t f (iso s x) = iso s (BitSeq.unary f x) :=
  Proofs.unary_eq s t f x

theorem binary_eq (f : Int → Int → Int) (x y : BitSeq) :
    binary s t f (iso s x) (iso s y) = iso s (BitSeq.binary f x y) :=
  Proofs.binary_eq s t f x y

theorem binary_finite (f : Int → Int → Int) (x y : BitSeq) {n m}
    (hx : x.len = some n) (hy : y.len = some m) (pos : 0 < max n m) :
    readSeq s t (binary s t f (iso s x) (iso s y)) =
      (BitVec.ofInt (max n m) (f x.toInteger y.toInteger)).toInt := by
  rw [binary_eq, readSeq_eq, BitSeq.binary_finite f x y hx hy pos]

theorem binary_unbounded (f : Int → Int → Int) (x y : BitSeq)
    (h : x.len = none ∨ y.len = none) :
    readSeq s t (binary s t f (iso s x) (iso s y)) = f x.toInteger y.toInteger := by
  rw [binary_eq, readSeq_eq, BitSeq.binary_unbounded f x y h]

/-- Two zero tags request width zero, which leaves the integer unbounded. -/
theorem binary_zero (f : Int → Int → Int) (x y : BitSeq) (hx : x.len = some 0) (hy : y.len = some 0) :
    binary s t f (iso s x) (iso s y) = writeSeq s t (option s .nat none) (f x.toInteger y.toInteger) := by
  erw [binary_eq, writeSeq_eq, BitSeq.binary, show BitSeq.joinLen x y = some 0 by simp [BitSeq.joinLen, hx, hy],
    BitSeq.fromInteger_zero]
  rfl

end Silmaril.Logic.Lem.Library.Word.Bodies
