module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Defs
public import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Return

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Proofs
open Packet Relations Event WitnessSmt InstalledOrder

variable {s : Bodies} {d : SiteBodies} {fs : Table} {c : Extension} {rs : Rows} {u : View}

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem returnAttached : attachedReturn allRows = true :=
  Bool.and_eq_true_iff.mpr ⟨decisionAttached,decide_eq_true (by resolve_refl)⟩

theorem returnCoverage (link : attachedReturn rs = true) :
    (selectReturn rs).map Prod.fst = returnSlots ∧ returnSlots.Pairwise (· < ·) ∧
    (selectReturn rs).length = 497 := by
  have old := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp link).1).1
  have profile := (Bool.and_eq_true_iff.mp old).1
  have labels := (of_decide_eq_true (Bool.and_eq_true_iff.mp profile).2).1
  have exactSlots : (selectReturn rs).map Prod.fst = returnSlots := by
    simp only [selectReturn,decisionWith,selectLimits,List.map_append,List.map_take,List.map_drop,labels]
    resolve_refl
  refine ⟨exactSlots,?_,?_⟩
  · simp only [returnSlots,decisionSlotsWith,List.pairwise_append,List.mem_append,List.mem_range'_1,
      List.mem_cons,List.not_mem_nil,or_false]
    repeat' first
      | apply And.intro
      | exact List.pairwise_lt_range'
      | (intro a ha b hb; omega)
      | decide +kernel
  · rw [← List.length_map (f := Prod.fst),exactSlots]
    decide +kernel

theorem restrictReturn (sat : Satisfied fs c rs) : Satisfied fs c (selectReturn rs) := by
  intro r hr
  apply sat
  simp only [selectReturn,decisionWith,selectLimits,List.mem_append] at hr
  repeat' first | exact List.mem_of_mem_drop (List.mem_of_mem_take hr) | rcases hr with hr|hr

theorem returnSupports (link : attachedReturn rs = true)
    (sat : Satisfied fs c (selectReturn rs)) :
    Satisfied fs c (selectDecision rs) ∧ Satisfied fs c returnRows := by
  rw [← of_decide_eq_true (Bool.and_eq_true_iff.mp link).2]
  constructor <;> intro r hr <;> apply sat <;>
    simp only [selectReturn,selectDecision,decisionWith,List.append_nil,returnCuts,List.mem_append]
      at hr ⊢ <;> grind only

theorem namedReturn {v : OperandBodies} {w : DecisionBodies} {b : ReturnBodies}
    (a : ReturnAdmits s d v w b fs) (link : attachedReturn rs = true)
    (sat : Satisfied fs c (selectReturn rs)) (p : project fs c = some u) :
    PayloadEquations s d v c u ∧ Decided d v w c u ∧ Returned v b fs c := by
  obtain ⟨old,extra⟩ := returnSupports link sat
  have dl := (Bool.and_eq_true_iff.mp link).1
  obtain ⟨eq,h⟩ := decision a.decision dl old p
  obtain ⟨lo,hi⟩ := operandLimits a.decision.operands (Bool.and_eq_true_iff.mp dl).1
    (decisionSupports dl old).1
  obtain ⟨copy,num,bind,read⟩ := returnOfLoad a extra h.last
    (by unfold eval; rw [lo]; decide) (by unfold eval; rw [hi]; decide)
  exact ⟨eq,h,copy,num,bind,read⟩

private def loadReturn : Option ReturnBodies := do
  return ⟨← loadBody finalArg .lint,← loadNamed (nVar 572) 573,← body resultName .lint⟩

private theorem foundReturn : loadReturn.isSome = true := by decide +kernel

theorem returnAdmitted : ∃ s d v w b, ReturnAdmits s d v w b model := by
  obtain ⟨s,d,v,w,a⟩ := decisionAdmitted
  refine ⟨s,d,v,w,loadReturn.get foundReturn,a,?_,?_⟩ <;> resolve_refl

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Proofs
