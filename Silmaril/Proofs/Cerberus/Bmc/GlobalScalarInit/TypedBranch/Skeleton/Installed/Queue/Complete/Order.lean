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

theorem decisionProof :
    ∃ u s d v w, project model chosen = some u ∧ Extract.DecisionAdmits s d v w model ∧
      Extract.PayloadEquations s d v chosen u ∧ Extract.Decided d v w chosen u := by
  obtain ⟨s,d,b,w,a⟩ := Extract.decisionAdmitted
  have sat := Extract.restrictDecision Complete.certified.2.2.2.1
  exact ⟨v,s,d,b,w,projected,a,Extract.decision a Extract.decisionAttached sat projected⟩

theorem readerProof :
    ∃ u s d v, project model chosen = some u ∧ Extract.OperandAdmits s d v model ∧
      Extract.PayloadEquations s d v chosen u ∧ d.branch.eval chosen .e0 .e0 = false ∧
      Extract.ReaderValues u false ∧ v.first.eval chosen .e0 .e0 = .specified 18 ∧
      v.last.eval chosen .e0 .e0 = .specified 31 := by
  obtain ⟨u,s,d,b,_,p,a,eq,h⟩ := decisionProof
  exact ⟨u,s,d,b,p,a.operands,eq,h.flag,h.reads,h.first,h.last⟩

theorem instanceProof :
    ∃ u, project model chosen = some u ∧ Profile u.fixed 0 ∧ Equations u.fixed u.choices u.layers ∧
      (∀ i, u.fixed.active i = true → (u.fixed.kind i).isRead = true →
        Cat.RC11.LatestWrite (u.fixed.env u.choices) i (u.choices.rf i)) ∧
      (script u.fixed).Holds (encode u.choices) ∧
      (u.fixed.active 3 = true ∧ (u.fixed.kind 3).isRead = true ∧ u.choices.rf 3 = 2) ∧
      (u.fixed.active 6 = true ∧ (u.fixed.kind 6).isRead = true ∧ u.choices.rf 6 = 5) := by
  obtain ⟨u,_,_,_,p,a,_,_,reads,_⟩ := readerProof
  have same := Option.some.inj (p.symm.trans projected)
  subst u
  have sat := Extract.restrictProfile Complete.certified.2.2.2.1
  obtain ⟨shape,laws,last,scriptOk⟩ := Extract.transport a.profile Extract.profileAttached sat projected
  exact ⟨v,projected,shape,laws,last,scriptOk,
    ⟨reads.active 3,by decide +kernel,reads.guardSource⟩,
    ⟨reads.active 6,by decide +kernel,reads.reloadSource⟩⟩

theorem returnProof :
    ∃ u s d v w b, project model chosen = some u ∧ Extract.ReturnAdmits s d v w b model ∧
      Extract.PayloadEquations s d v chosen u ∧ Extract.Decided d v w chosen u ∧
      Extract.Returned v b model chosen := by
  obtain ⟨s,d,x,w,b,a⟩ := Extract.returnAdmitted
  have sat := Extract.restrictReturn Complete.certified.2.2.2.1
  exact ⟨v,s,d,x,w,b,projected,a,Extract.namedReturn a Extract.returnAttached sat projected⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Proofs
