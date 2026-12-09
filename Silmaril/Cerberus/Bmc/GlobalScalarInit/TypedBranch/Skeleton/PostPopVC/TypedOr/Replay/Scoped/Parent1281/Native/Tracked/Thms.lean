module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Parent1281.Native.Tracked.Defs
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TrackedAttachment

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Parent1281.Native.Tracked

open Silmaril.Logic.Smt (SE)
open Bounds.Realization.Lower (ambient)
open Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC

/-- Extract the two interpreted bindings, effective activation, and false
VC conjunction from satisfaction of the unchanged packet. No constructor
coherence or assumption of either binding individually is needed here. -/
theorem conditions {r : Result} {q : Linked r} (a : Attachment q)
    (M : UModel (ambient r.packet)) (residual : SE → Bool) (h : Holds a M residual) :
    M.Holds (elaborated172 a.bindings) ∧ M.Holds (elaborated173 a.bindings) ∧
    active a M = true ∧ a.slot.items.all (leaf a M residual) = false :=
  TrackedAttachment.conditions a M residual h

/-- The wrapper can hold vacuously when the tracker is false. This does not
satisfy the separately activated query. -/
theorem inactive {r : Result} {q : Linked r} (a : Attachment q)
    (M : UModel (ambient r.packet)) (residual : SE → Bool) (h : active a M = false) :
    value a M residual (Bounds.wrapper a.slot.tracker.name a.slot.items) = true ∧
    ¬ Holds a M residual := by
  refine ⟨by simp [value,h], fun holds => ?_⟩
  have ht := (conditions a M residual holds).2.2.1
  rw [h] at ht
  contradiction

/-- Supply the two input premises of the closed parent from the attached
interpretation of the tracked query. PNVI constructor coherence remains an
explicit premise about the *same* model, not an assumed truth bit. -/
theorem parent_from_query {dag asserted table : ByteArray} {r : Result}
    (checked : validate dag asserted table = some r) {q : Linked r} (a : Attachment q)
    (M : UModel (ambient r.packet)) (residual : SE → Bool) (h : Holds a M residual)
    (d : Coherent (reduct a.bindings M)) (m : Replay.Model) :
    d.pointer (aliasValue (reduct a.bindings M)) ≠ .null :=
  TrackedAttachment.parent_from_query checked a M residual h d m

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Parent1281.Native.Tracked
