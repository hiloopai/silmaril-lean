module

public import Silmaril.Logic.Lem.Recursion.Nominal.Traversal.Terms
import Silmaril.Proofs.Logic.Lem.Recursion.Nominal.Traversal.Targets

/-! # Both constructor equations in the induced HOL and Isabelle models -/

public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Traversal
open Core Elaboration

theorem Exports.targets {v : Elaboration.Frame} {k a} (u : Exports v k a)
    (m : @Pattern.Includes v.types _ _ v.runtime u.h.model)
    (data : @Model.reduct v.types _ _ v.data v.runtime = @Data.model v.types) :
    letI := v.types; ClosedTargets (u.sides m.hom) v.runtime :=
  Proofs.targets u m data

/-- The completed link supplies both inclusions. Neither an equation
for the fresh symbol nor a traversal law is a premise. -/
theorem Linked.targets {t r fs k} {p : Standard.Prepared t} {b : DevelopmentWith r p.types fs}
    (x : Linked p.groups b k) (std : Component p.rules r p.types) :
    letI := b.world.types
    ClosedTargets (x.exports.sides (constructors p std b x.exports.h).hom) b.world.runtime :=
  x.exports.targets _ (b.world.dataLaw (by rw [b.files.extension.rules_eq]; rfl))

end Silmaril.Logic.Lem.Recursion.Nominal.Traversal
