module

public import Silmaril.Logic.Lem.Pattern.Vector.Coverage.Defs

public section
namespace Silmaril.Logic.Lem.Pattern.Vector.Proofs
open Core Datatype.Adapter
open Numeric (vectorHead)
variable {base : TypeModel} {F : Fragment} {n : Nat}

theorem bounded (k ν δ xs ys) (h : ∀ j, Coverage.Same k (xs j) (ys j)) :
    Coverage.Same k (read base ν δ xs) (read base ν δ ys) := by
  intro x path ok
  match path with
  | [] | false :: _ => rfl
  | true :: p =>
    apply Coverage.slots_agree (k := k) _ 0 p (by simp at ok; omega)
    intro j q hq
    simp only [cells]
    split
    · exact h 0 _ q hq
    · rfl

variable [O : @Observations (Numeric.Vector.types base)] {M : @Model (Numeric.Vector.types base) F}
  (h : O.named vectorHead = read base) (V : @Includes (Numeric.Vector.types base) _ _ M (Numeric.Vector.model base))

include h in
theorem indexed (a : Ty n) : letI := Numeric.Vector.types base; Indexed (Numeric.Vector.family V a) := by
  intro w i δ xs p
  let _ := Numeric.Vector.types base
  change observe δ a (((Numeric.Vector.get a w i).map V.hom).value M δ xs) p =
    O.named vectorHead _ _ _ xs (Coverage.slotPath i.val ++ p)
  rw [h]
  simp only [read, Coverage.address, cells, dite_eq_left i.isLt, Term.value, Numeric.Vector.eval_get]

include h in
theorem info_indexed {a : Ty n} {v : @VectorInfo (Numeric.Vector.types base) O _ _ M a}
    (e : Numeric.Vector.info? V a = some v) : letI := Numeric.Vector.types base; Indexed v.family := by
  cases a <;> simp only [Numeric.Vector.info?] at e <;> try contradiction
  split at e
  · split at e
    · cases e; exact indexed h V _
    · cases e
  · cases e

end Silmaril.Logic.Lem.Pattern.Vector.Proofs
