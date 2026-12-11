module

public import Silmaril.Logic.Lem.Library.Word.Bodies.Write
import Silmaril.Proofs.Logic.Lem.Library.Word.Bodies.Integer
import Silmaril.Proofs.Logic.Lem.Library.Word.Bodies.Write

/-! # Both directions of signed conversion in the compiled Word library -/

public section
namespace Silmaril.Logic.Lem.Library.Word.Bodies
variable {base} (s : Representation.Shapes (Scalar.types base)) (t : Surface.Target)
  (sign : Bool) (xs : List Bool) (i : Int)

theorem accumulator_fixed : step s t (accumulator s t) = accumulator s t :=
  Proofs.accumulator_fixed s t

theorem step_iff (f : Int → List Bool → Int) :
    step s t f = f ↔ f = (fun i l => l.foldl (fun n b => n * 2 + b.toInt) i) :=
  Proofs.step_iff s t f

theorem readBits_eq : readBits s t (sign,xs) = BitSeq.integer sign xs :=
  Proofs.readBits_eq s t xs sign

theorem readBits_signed : readBits s t (sign,xs) = (BitSeq.signedBits sign xs).toInt :=
  (readBits_eq s t sign xs).trans (BitSeq.integer_eq sign xs)

theorem writeBits_eq : writeBits s t i = ((BitSeq.infinite i).sign, (BitSeq.infinite i).low) :=
  Proofs.writeBits_eq s t i

theorem read_write_bits : readBits s t (writeBits s t i) = i := by
  rw [writeBits_eq, readBits_eq, BitSeq.integer_infinite]

theorem write_read_bits : writeBits s t (readBits s t (sign,xs)) = (sign, BitSeq.trim sign xs) := by
  rw [readBits_eq, writeBits_eq, BitSeq.infinite_integer]

theorem readSeq_eq (z : BitSeq) : readSeq s t (iso s z) = z.toInteger :=
  Proofs.readSeq_eq s t z

theorem writeSeq_eq (l : Option Nat) :
    writeSeq s t (option s .nat l) i = iso s (BitSeq.fromInteger l i) :=
  Proofs.writeSeq_eq s t i l

theorem read_write_unbounded : readSeq s t (writeSeq s t (option s .nat none) i) = i := by
  erw [writeSeq_eq, readSeq_eq, BitSeq.fromInteger_unbounded]

theorem write_zero : writeSeq s t (option s .nat (some (0 : Nat))) i = writeSeq s t (option s .nat none) i := by
  erw [writeSeq_eq, writeSeq_eq, BitSeq.fromInteger_zero]; rfl

theorem read_write_finite {n : Nat} (hn : 0 < n) :
    readSeq s t (writeSeq s t (option s .nat (some n)) i) = (BitVec.ofInt n i).toInt := by
  erw [writeSeq_eq, readSeq_eq, (BitSeq.fromInteger_finite i hn).2]

end Silmaril.Logic.Lem.Library.Word.Bodies
