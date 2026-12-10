module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Thms

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Proofs
open WitnessSmt InstalledOrder
set_option maxRecDepth 4096

private theorem total : ∀ i, (vertex model chosen i).isSome = true ∧
    ∀ j, (edge model chosen i j).isSome = true := by decide +kernel

private def v : View :=
  ⟨fun i => (vertex model chosen i).get (total i).1,fun i j => (edge model chosen i j).get ((total i).2 j)⟩

private theorem projected : project model chosen = some v := by
  unfold project
  rw [dite_eq_left total]
  rfl

theorem instanceProof :
    ∃ u, project model chosen = some u ∧ Profile u.fixed 0 ∧ Equations u.fixed u.choices u.layers ∧
      (∀ i, u.fixed.active i = true → (u.fixed.kind i).isRead = true →
        Cat.RC11.LatestWrite (u.fixed.env u.choices) i (u.choices.rf i)) ∧
      (script u.fixed).Holds (encode u.choices) ∧
      (u.fixed.active 3 = true ∧ (u.fixed.kind 3).isRead = true ∧ u.choices.rf 3 = 2) ∧
      (u.fixed.active 6 = true ∧ (u.fixed.kind 6).isRead = true ∧ u.choices.rf 6 = 5) := by
  obtain ⟨_,_,a⟩ := Extract.profileAdmitted
  have sat := Extract.restrictProfile Complete.certified.2.2.2.1
  obtain ⟨shape,laws,last,scriptOk⟩ := Extract.transport a Extract.profileAttached sat projected
  exact ⟨v,projected,shape,laws,last,scriptOk,by decide +kernel⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Proofs
