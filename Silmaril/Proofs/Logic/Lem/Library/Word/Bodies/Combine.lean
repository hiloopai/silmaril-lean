module

public import Silmaril.Logic.Lem.Library.Word.Bodies.Combine
public import Silmaril.Logic.Lem.Library.Word.Bodies.Thms
import Silmaril.Logic.Lem.Recursion.Spine.Ordered.Boundary.Linked
import all Silmaril.Proofs.Logic.Lem.Library.Word.Bodies.Arithmetic
import Silmaril.Proofs.Logic.Lem.Library.Word.Bodies.View

public section
namespace Silmaril.Logic.Lem.Library.Word.Bodies.Proofs
open Core Compiled
open Recursion.Spine.Ordered.Boundary.Examples (both padded_zip)
open scoped Shallow
set_option maxRecDepth 60000
variable {base} (s : Representation.Shapes (Scalar.types base)) (t : Surface.Target)

private theorem combine_code (f : Bool → Bool → Bool) (x y : Den base seq) :
    combine s t f x y =
      let a := cleanBitSeq s t x
      let b := cleanBitSeq s t y
      let u := readFields s a
      let v := readFields s b
      let z := cleanBitSeq s t (make s (join s u.1 v.1) (f u.2.1 v.2.1)
        (both (t == .isabelle) f u.2.1 u.2.2 v.2.1 v.2.2))
      let row := if hit s b then z else z
      if hit s a then row else row := by lem_rfl

private theorem pad_to_max (x y : BitSeq) :
    x.boolList (max x.low.length y.low.length) =
      x.low ++ List.replicate (y.low.length - x.low.length) x.sign := by
  unfold BitSeq.boolList
  rw [List.take_of_length_le (Nat.le_max_left _ _)]
  congr 2
  omega

private theorem combine_zip (isa : Bool) (f : Bool → Bool → Bool) (x y : BitSeq) :
    both isa f x.sign x.low y.sign y.low =
      let k := max x.low.length y.low.length
      (x.boolList k).zipWith f (y.boolList k) := by
  dsimp only
  rw [padded_zip, pad_to_max x y, max_comm, pad_to_max y x]

theorem combine_eq (f : Bool → Bool → Bool) (x y : BitSeq) :
    combine s t f (iso s x) (iso s y) = iso s (BitSeq.combine f x y) := by
  rw [combine_code, clean_eq, clean_eq]
  dsimp only
  rw [ite_self, ite_self, read_iso, read_iso]
  dsimp only
  rw [join_eq, combine_zip]
  let z := BitSeq.mk (BitSeq.joinLen x y) (f x.sign y.sign)
    ((x.clean.boolList (max x.clean.low.length y.clean.low.length)).zipWith f
      (y.clean.boolList (max x.clean.low.length y.clean.low.length)))
  change cleanBitSeq s t (make s (option s .nat z.len) z.sign z.low) = iso s z.clean
  rw [make_iso, clean_eq]

theorem bitwise_eq (op : LogicOp) :
    Bitwise.run s t op = combine s t (BitSeq.logical op) := by
  cases op <;> lem_rfl

end Silmaril.Logic.Lem.Library.Word.Bodies.Proofs
