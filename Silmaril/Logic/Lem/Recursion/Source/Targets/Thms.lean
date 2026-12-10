module

public import Silmaril.Logic.Lem.Recursion.Source.Targets.Defs
import Silmaril.Proofs.Logic.Lem.Recursion.SourceTargets

/-! # Model construction and conservative transfer after checking source recursion -/

public section

namespace Silmaril.Logic.Lem.Recursion.Source

open Core

/-- Use on the final reduct returned by `declared` or `declaredIn`.
The predicate supplies totality. No target equations are assumed. -/
theorem Declares.realized {s t span ts bs p before after}
    (d : Declares t before s ⟨span, .value (.recursive ts bs)⟩ p after)
    (std : Standard before) : Realized s bs after :=
  d.imp (fun h => Proofs.groupRealized h std) (fun h => Proofs.curriedRealized h std)

/-- The structural certificate works in *every* old model. Adjoining
the generated equations preserves and reflects old-fragment consequence. -/
theorem Accepted.entails_iff {w s bs} (q : Accepted w s bs)
    (ps : Set (Sentence w.frag)) (p : Sentence w.frag) :
    (Core.plain.room w.frag).Entails ps p ↔
      (ToHOL.family.plain.room (target w.frag q.header.sig)).Entails
        (ToHOL.Recursive.equations q.group ∪ ToHOL.Recursive.old q.header.sig '' ps)
        (ToHOL.Recursive.old q.header.sig p) :=
  ToHOL.Recursive.entails_iff _ _ _ fun M _ =>
    @Group.structural_total M.types _ _ _ _ q.group q.checked M.terms

end Silmaril.Logic.Lem.Recursion.Source
