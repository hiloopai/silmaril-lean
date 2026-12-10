module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Thms
import Silmaril.Cerberus.Bmc.BaseWitness.Thms
import Silmaril.Cerberus.Bmc.WitnessSmt.Thms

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

private theorem shape : Profile v.fixed 0 := by decide +kernel
private theorem laws : Equations v.fixed v.choices v.layers := Extract.recorded projected
private theorem values : ∀ i, v.fixed.active i = true → (v.fixed.kind i).isRead = true →
    v.fixed.value.check i (v.choices.rf i) = true := by decide +kernel

theorem instanceProof :
    ∃ u, project model chosen = some u ∧ Profile u.fixed 0 ∧ Equations u.fixed u.choices u.layers ∧
      (∀ i, u.fixed.active i = true → (u.fixed.kind i).isRead = true →
        Cat.RC11.LatestWrite (u.fixed.env u.choices) i (u.choices.rf i)) ∧
      (script u.fixed).Holds (encode u.choices) ∧
      (u.fixed.active 3 = true ∧ (u.fixed.kind 3).isRead = true ∧ u.choices.rf 3 = 2) ∧
      (u.fixed.active 6 = true ∧ (u.fixed.kind 6).isRead = true ∧ u.choices.rf 6 = 5) := by
  have pass := passes shape laws fun i a r => (BaseWitness.value_iff _ _ _).mp (values i a r)
  exact ⟨v,projected,shape,laws,fun _ a r => latest shape laws a r,
    ((encode_represents _).script_holds_iff _).mpr pass,by decide +kernel⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Proofs
