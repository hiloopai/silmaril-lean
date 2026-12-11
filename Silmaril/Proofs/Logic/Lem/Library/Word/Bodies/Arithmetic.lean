module

public import Silmaril.Logic.Lem.Library.Word.Bodies.Arithmetic
public import Silmaril.Logic.Lem.Library.Word.Bodies.Conversions
public import Silmaril.Logic.Lem.Library.Word.SequenceOps
import Silmaril.Proofs.Logic.Lem.Library.Word.Bodies.View
import all Silmaril.Logic.Lem.Library.Word.Bodies.Context

public section
namespace Silmaril.Logic.Lem.Library.Word.Bodies.Proofs
open Core
open scoped Shallow
set_option maxRecDepth 60000
variable {base} (s : Representation.Shapes (Scalar.types base)) (t : Surface.Target)

private theorem unary_code (f : Int → Int) (x : Den base seq) :
    unary s t f x =
      let y := writeSeq s t (readFields s x).1 (f (readSeq s t x))
      if hit s x then y else y := by lem_rfl

theorem unary_eq (f : Int → Int) (x : BitSeq) :
    unary s t f (iso s x) = iso s (BitSeq.unary f x) := by
  rw [unary_code, read_iso, readSeq_eq]; dsimp only; rw [ite_self, writeSeq_eq]; rfl

private def join (u v : Den base (opt .nat)) :=
  let n : Nat := get s .nat u
  let m : Nat := get s .nat v
  if (if test s .nat 1 u then test s .nat 1 v else false) then
    just s .nat (if decide (m ≤ n) then n else m)
  else nothing s .nat

private theorem binary_code (f : Int → Int → Int) (x y : Den base seq) :
    binary s t f x y =
      let z := writeSeq s t (join s (readFields s x).1 (readFields s y).1)
        (f (readSeq s t x) (readSeq s t y))
      let row := if hit s y then z else z
      if hit s x then row else row := by lem_rfl

private theorem join_eq (x y : BitSeq) :
    join s (option s .nat x.len) (option s .nat y.len) = option s .nat (BitSeq.joinLen x y) := by
  unfold join BitSeq.joinLen
  dsimp only
  erw [test_eq, test_eq]
  cases x.len <;> cases y.len
  case some.some n m =>
    erw [get_eq, get_eq]
    have h : (if decide (m ≤ n) then n else m) = max n m := by split <;> simp_all; omega
    erw [h]; exact just_eq s .nat _
  all_goals exact nothing_eq s .nat

theorem binary_eq (f : Int → Int → Int) (x y : BitSeq) :
    binary s t f (iso s x) (iso s y) = iso s (BitSeq.binary f x y) := by
  rw [binary_code, read_iso, read_iso, readSeq_eq, readSeq_eq]; dsimp only
  rw [ite_self, ite_self, join_eq, writeSeq_eq]; rfl

end Silmaril.Logic.Lem.Library.Word.Bodies.Proofs
