module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Bounds.Defs
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Bounds

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Bounds

open GuardBinding.Semantics (Valuation)

/-- Agreement in the shared projected model, not a realization theorem for
all models of the original solver query. -/
theorem comparison_agrees {p : LinkedPacket} {s : Side} {i : Nat} (q : Linked p s i)
    (v : Valuation) (x : PNVI) (m : Replay.Model) :
    Replay.Holds p.nodes (realize v x m) i ↔ predicate x s q.name :=
  Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Bounds.comparison_agrees q v x m

/-- The same bits and row evaluator used by the installed packet. The
comparison is a payload subterm, not an independently asserted row. -/
theorem comparison_bit {p : LinkedPacket} {s : Side} {i : Nat} (q : Linked p s i)
    (v : Valuation) (x : PNVI) (m : Replay.Model) :
    Row.eval (Replay.Boolean.bits (realize v x m)) (.fixed (term s q.name)) = true ↔
      predicate x s q.name :=
  Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Bounds.comparison_bit q v x m

/-- Decompose the actual packet evaluation using the same interpretation
as `comparison_agrees`. The separate tracker is required, not defaulted. -/
theorem installed_agrees {p : LinkedPacket} (b : Slot p) (v : Valuation) (x : PNVI) (m : Replay.Model) :
    Packet.eval (Replay.Boolean.bits (realize v x m)) p.packet = true ↔
      (b.priorRows.all (Row.eval (Replay.Boolean.bits (realize v x m))) = true ∧
       v.bool (Installed.smtName b.tracker.name) = true ∧ ¬ Replay.evalAll (realize v x m) b.items) :=
  Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Bounds.installed_agrees b v x m

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Bounds
