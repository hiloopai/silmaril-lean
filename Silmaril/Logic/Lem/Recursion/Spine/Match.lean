module

public import Silmaril.Logic.Lem.Recursion.Spine.Source
public import Silmaril.Logic.Lem.Pattern.Primitives.Thms

/-! # Ordered patterns for the curried list split -/

@[expose] public section

namespace Silmaril.Logic.Lem.Recursion.Spine

open Core
open Silmaril.Logic.Lem.Pattern (Pat Includes Observations)

variable {w : Elaboration.World} {s : Elaboration.Scope} {b : Source.Binding} (o : Origin w s b)
    {I : TypeModel} [Observations] (N : Model (w.frag.sum (decl o.sig.result)))
    (std : N.reduct (w.data.comp Hom.left) = Data.model)

/-- An arm returns a function of all the original parameters. Only
the head and tail are introduced by matching. -/
def Origin.matrix :
    List (Lem.Pattern.Clause (N.sum Lem.Pattern.Primitives.model) [] (.list o.elt) o.sig.result) :=
  let D : Includes (N.sum Lem.Pattern.Primitives.model) Data.model := ⟨(w.data.comp Hom.left).comp Hom.left, std⟩
  let P : Includes (N.sum Lem.Pattern.Primitives.model) Lem.Pattern.Primitives.model := ⟨Hom.right, rfl⟩
  [⟨.via (.nil P o.elt) .wild, by exact List.nodup_nil, o.arms.nil.map Hom.left⟩,
   ⟨Pat.cons D P (.bind o.split.hd) (.bind o.split.tl), by
      change [o.split.tl, o.split.hd].Nodup
      exact (List.nodup_append.mp (show ([_, _] ++ _).Nodup from o.split.distinct)).1,
      o.arms.cons.map Hom.left⟩]

end Silmaril.Logic.Lem.Recursion.Spine
