module

public import Silmaril.Logic.Lem.Recursion.Spine.Ordered.Boundary.Source
import Silmaril.Proofs.Logic.Lem.Recursion.Spine.Ordered.Boundary.Locality

/-! # Restriction of the two-list equation to its empty-left slice -/

public section
namespace Silmaril.Logic.Lem.Recursion.Spine.Ordered.Boundary
open Core
variable {F : Fragment} {n : Nat} {a b t : Ty n} {I : TypeModel}
  {L : Hom Lists.fragment F} {left : Focus a t} {e : Arms F b t}
  (q : Checked L left e) (M : Model F) (hl : M.reduct L = Lists.model)

include hl in
/-- Solving the original equation *only on the empty-left slice*
is equivalent to agreeing there with the complete right fold. No
constraint is placed on the candidate outside the slice. -/
theorem Checked.boundary_iff (f : Model (decl t)) :
    (∀ δ, left.At [] (f _ .fresh δ) (e.pos.diagonal (e.value (M.sum f) δ))) ↔
    (∀ δ, left.At [] (f _ .fresh δ) (q.fold.implementation M _ .fresh δ)) :=
  Proofs.boundary_iff q M hl f

end Silmaril.Logic.Lem.Recursion.Spine.Ordered.Boundary
