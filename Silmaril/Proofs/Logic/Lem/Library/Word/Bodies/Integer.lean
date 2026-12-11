module

public import Silmaril.Logic.Lem.Library.Word.Bodies.Integer
import Silmaril.Proofs.Logic.Lem.Library.Word.Bodies.Sequence
import Silmaril.Proofs.Logic.Lem.Library.Word.Bodies.View
import Silmaril.Proofs.Logic.Lem.Library.Word.Bodies.Lists
import all Silmaril.Logic.Lem.Library.Word.Bodies.Context

public section
namespace Silmaril.Logic.Lem.Library.Word.Bodies.Proofs
open scoped Shallow
set_option maxRecDepth 60000
variable {base} (s : Representation.Shapes (Scalar.types base)) (t : Surface.Target)
variable (f : Int → List Bool → Int) (x : Int) (xs : List Bool)

private theorem step_nil : step s t f x [] = x := by lem_rfl
private theorem step_true : step s t f x (true :: xs) = f (x * 2 + 1) xs := by lem_rfl
private theorem step_false : step s t f x (false :: xs) = f (x * 2) xs := by lem_rfl

private theorem step_cons (b : Bool) : step s t f x (b :: xs) = f (x * 2 + b.toInt) xs := by
  cases b
  · simpa using step_false s t f x xs
  · exact step_true s t f x xs

private theorem accumulator_code : accumulator s t x xs =
    (xs.foldr (fun _ => step s t) (fun i _ => i)) x xs := by lem_rfl

theorem accumulator_fixed : step s t (accumulator s t) = accumulator s t := by
  funext i l
  cases l with
  | nil => rw [step_nil, accumulator_code]; rfl
  | cons b bs => rw [step_cons, accumulator_code, accumulator_code, List.foldr_cons, step_cons]

theorem step_iff : step s t f = f ↔ f = (fun i l => l.foldl (fun n b => n * 2 + b.toInt) i) := by
  constructor
  · intro h
    funext i l
    induction l generalizing i with
    | nil => rw [← h, step_nil]; rfl
    | cons b l ih => rw [← h, step_cons, ih]; rfl
  · rintro rfl
    funext i l
    cases l with
    | nil => rw [step_nil]; rfl
    | cons b l => rw [step_cons]; rfl

private theorem bits_code (sign : Bool) : readBits s t (sign,xs) =
    if sign then -(accumulator s t 0 (Dependencies.reverseMap s t Bool.not xs) + 1)
    else accumulator s t 0 (Dependencies.reverse s t xs) := by lem_rfl

theorem readBits_eq (sign : Bool) : readBits s t (sign,xs) = BitSeq.integer sign xs := by
  rw [bits_code, Dependencies.Proofs.reverseMap_value, Dependencies.Proofs.reverse_value,
    (step_iff s t _).mp (accumulator_fixed s t)]
  rfl

private theorem seq_code (z : Den base seq) : readSeq s t z =
    let y := Compiled.cleanBitSeq s t z
    let v := readBits s t (readFields s y).2
    if hit s y then v else v := by lem_rfl

theorem readSeq_eq (z : BitSeq) : readSeq s t (iso s z) = z.toInteger := by
  rw [seq_code, clean_eq]; dsimp only
  rw [ite_self, read_iso, readBits_eq]
  rfl

end Silmaril.Logic.Lem.Library.Word.Bodies.Proofs
