module

public import Silmaril.Calculi.ForspTyped.Partial.Defs

public section
namespace Silmaril.Calculi.ForspCategory.Proofs

open Forsp ForspTyped.Partial

theorem boundary_append {S D P : Type} {q : S} {xs ys : List (Obj S D P)}
    (hx : Boundary q xs) (hy : Boundary q ys) : Boundary q (xs ++ ys) := by
  induction hx with
  | nil => exact hy
  | quote _ ih => exact .quote ih
  | word hv _ ih => exact .word hv ih

end Silmaril.Calculi.ForspCategory.Proofs
