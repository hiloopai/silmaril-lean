module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Examples.Continuation
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Examples.HOL4
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Examples.Isabelle
import Silmaril.Proofs.Logic.Lem.Standard.VerifiedTargets.Examples

/-! # Both selected list instances and a failed slot check -/

public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Examples

/-- A type-correct constant that drops its head is impossible for any
representation, regardless of the chosen bijection on list carriers. -/
theorem dropped_head : ¬ Nonempty
    (Lem.ToHOL.Representation binding (world true).runtime Fin.elim0 (listModel (fun _ xs => xs))) :=
  Proofs.dropped_head

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Examples
