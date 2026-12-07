module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Asserted.Defs
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Asserted

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Asserted

open Silmaril.Logic.Smt

/-- Under the queue and effective tracker assumptions, each checked asserted
leaf concludes that very Boolean input. Nothing is inferred about a parent
proof node, local hypothesis, or the validity of the complete refutation. -/
theorem check_sound {p : LinkedPacket} {a : Projection} {v : SE → Bool}
    (h : check p a = true) (inputs : InputsTrue p v) (l : Leaf) (hl : l ∈ a.leaves) :
    ∃ t, boolTerm p l.conclusion = some t ∧ v t = true :=
  Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Asserted.check_sound h inputs l hl

theorem validate_sound {wire projection : ByteArray} (h : validate wire projection = true) :
    ∃ p a, decodeLinked true wire = some p ∧ decode projection = some a ∧
      ∀ v, InputsTrue p v → ∀ l ∈ a.leaves, ∃ t, boolTerm p l.conclusion = some t ∧ v t = true :=
  Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Asserted.validate_sound h

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Asserted
