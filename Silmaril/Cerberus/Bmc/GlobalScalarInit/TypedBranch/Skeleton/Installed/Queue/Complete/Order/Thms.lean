module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Thms
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order

open WitnessSmt InstalledOrder

/-- Invert constructor results on the entire Event carrier. The vertex
decoder separately checks each aid against this packet's rank. -/
theorem inverseRanks :
    (∀ i, rank (symbol i) = i) ∧ (∀ e, symbol (rank e) = e) :=
  ⟨by decide +kernel, by intro e; cases e <;> rfl⟩

/-- The profile, equations and selected-value transport all follow
from attached root satisfaction on the same successful projection. -/
theorem captured :
    Satisfied model chosen allRows ∧
    ∃ u, project model chosen = some u ∧ Profile u.fixed 0 ∧ Equations u.fixed u.choices u.layers ∧
      (∀ i, u.fixed.active i = true → (u.fixed.kind i).isRead = true →
        Cat.RC11.LatestWrite (u.fixed.env u.choices) i (u.choices.rf i)) ∧
      (script u.fixed).Holds (encode u.choices) ∧
      (u.fixed.active 3 = true ∧ (u.fixed.kind 3).isRead = true ∧ u.choices.rf 3 = 2) ∧
      (u.fixed.active 6 = true ∧ (u.fixed.kind 6).isRead = true ∧ u.choices.rf 6 = 5) :=
  ⟨Complete.certified.2.2.2.1,Proofs.instanceProof⟩

/-- Specialize the decision implication to the full certificate. -/
theorem capturedDecision :
    ∃ u s d v w, project model chosen = some u ∧ Extract.DecisionAdmits s d v w model ∧
      Extract.PayloadEquations s d v chosen u ∧ Extract.Decided d v w chosen u :=
  Proofs.decisionProof

/-- The original operand readout, now using the derived flag. -/
theorem capturedOperands :
    ∃ u s d v, project model chosen = some u ∧ Extract.OperandAdmits s d v model ∧
      Extract.PayloadEquations s d v chosen u ∧ d.branch.eval chosen .e0 .e0 = false ∧
      Extract.ReaderValues u false ∧ v.first.eval chosen .e0 .e0 = .specified 18 ∧
      v.last.eval chosen .e0 .e0 = .specified 31 :=
  Proofs.readerProof

/-- Apply the generic implication to the complete certificate and the
same projection. No assumption about the printed result is needed. -/
theorem capturedReturn :
    ∃ u s d v w b, project model chosen = some u ∧ Extract.ReturnAdmits s d v w b model ∧
      Extract.PayloadEquations s d v chosen u ∧ Extract.Decided d v w chosen u ∧
      Extract.Returned v b model chosen :=
  Proofs.returnProof

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order
