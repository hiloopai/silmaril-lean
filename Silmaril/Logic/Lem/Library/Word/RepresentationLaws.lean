module

public import Silmaril.Logic.Lem.Library.Word.Representation
import Silmaril.Proofs.Logic.Lem.Library.Word.Representation

/-! # The representation at the public constructor of a linked file -/

public section
namespace Silmaril.Logic.Lem.Library.Word.Representation
open Core Elaboration Silmaril.Logic.Lem.Datatype.Adapter

/-- Requires the actual source declaration and complete datatype schemas.
The existence and value of the exported symbol follow from linking. -/
theorem linked_constructor {P : Prepared} {t inputs ds}
    (dev : DevelopmentWith ((P.rules t).union (Pattern.Linker.rulesWith P.patternProfile t P.types) rfl)
      P.types inputs)
    (src : InSources inputs ["Word"] (.types ds))
    (names : (Silmaril.Logic.Lem.Datatype.Source.inductives ds).map (·.name.val) = ["bitSequence"])
    (shape : Recognized P) :
    let v := dev.world
    letI := v.types
    let g := group shape.old shape.mem
    let h := (congrArg (maybeGroup shape.prior).Realizes dev.files.extension.types_eq).mpr shape.maybeLaw
    ∃ (z : v.frag.Const (scheme g (0 : Fin 1) (0 : Fin 1))) (law : g.Realizes v.types),
      v.lookup ["Word", "BitSeq"] = some ⟨_, z⟩ ∧ ∀ x,
        (equiv h law).symm (Curried.uncurry Fin.elim0 _ _ (v.runtime _ z Fin.elim0)
          (arguments h shape.mem x)) = x :=
  Proofs.constructor (declaredWithPatterns dev src) names shape dev.files.extension.types_eq

end Silmaril.Logic.Lem.Library.Word.Representation
