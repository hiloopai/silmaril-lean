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

/-- Extract.recorded and Extract.holds derive the equations and
selected values from attached root satisfaction. Only the order profile
is checked separately for that transport on the same projection. -/
theorem captured :
    Satisfied model chosen allRows ∧
    ∃ u, project model chosen = some u ∧ Profile u.fixed 0 ∧ Equations u.fixed u.choices u.layers ∧
      (∀ i, u.fixed.active i = true → (u.fixed.kind i).isRead = true →
        Cat.RC11.LatestWrite (u.fixed.env u.choices) i (u.choices.rf i)) ∧
      (script u.fixed).Holds (encode u.choices) ∧
      (u.fixed.active 3 = true ∧ (u.fixed.kind 3).isRead = true ∧ u.choices.rf 3 = 2) ∧
      (u.fixed.active 6 = true ∧ (u.fixed.kind 6).isRead = true ∧ u.choices.rf 6 = 5) :=
  ⟨Complete.certified.2.2.2.1,Proofs.instanceProof⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order
