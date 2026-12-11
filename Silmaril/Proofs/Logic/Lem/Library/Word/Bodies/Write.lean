module

public import Silmaril.Logic.Lem.Library.Word.Bodies.Write
import Silmaril.Proofs.Logic.Lem.Library.Word.Bodies.Sequence
import Silmaril.Proofs.Logic.Lem.Library.Word.Bodies.Lists
import Silmaril.Proofs.Logic.Lem.Library.Word.Bodies.View
import all Silmaril.Logic.Lem.Library.Word.Bodies.Context

public section
namespace Silmaril.Logic.Lem.Library.Word.Bodies.Proofs
open scoped Shallow

set_option maxRecDepth 60000
variable {base} (s : Representation.Shapes (Scalar.types base)) (t : Surface.Target) (i : Int)

private theorem writeBits_code : writeBits s t i =
    if decide (i < 0) then (true, Dependencies.map s t Bool.not (extract s t [] (-(i+1)).natAbs))
    else (false, extract s t [] i.natAbs) := by lem_rfl

theorem writeBits_eq : writeBits s t i = ((BitSeq.infinite i).sign, (BitSeq.infinite i).low) := by
  rw [writeBits_code, Dependencies.Proofs.map_value, extract_eq]
  cases i with
  | ofNat n => simp [BitSeq.infinite]
  | negSucc n =>
    have h : -(Int.negSucc n + 1) = (n : Int) := by omega
    rw [h]; simp [BitSeq.infinite]

private theorem writeSeq_code (n : Den base (opt .nat)) :
    writeSeq s t n i = Compiled.resizeBitSeq s t n
      (make s (nothing s .nat) (writeBits s t i).1 (writeBits s t i).2) := by lem_rfl

theorem writeSeq_eq (l : Option Nat) :
    writeSeq s t (option s .nat l) i = iso s (BitSeq.fromInteger l i) := by
  rw [writeSeq_code, writeBits_eq, nothing_eq]
  have h := make_iso s (BitSeq.infinite i)
  rw [BitSeq.infinite_length] at h
  exact (congrArg (Compiled.resizeBitSeq s t (option s .nat l)) h).trans
    (resize_eq s t (BitSeq.infinite i) l)

end Silmaril.Logic.Lem.Library.Word.Bodies.Proofs
