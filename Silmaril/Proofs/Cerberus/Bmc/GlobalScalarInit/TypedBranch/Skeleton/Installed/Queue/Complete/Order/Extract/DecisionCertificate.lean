module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Defs
public import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.OperandCertificate
public import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Decision

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Proofs
open Packet Relations Event WitnessSmt InstalledOrder

variable {s : Bodies} {d : SiteBodies} {fs : Table} {c : Extension} {rs : Rows} {u : View}

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem decisionAttached : attachedDecision allRows = true :=
  Bool.and_eq_true_iff.mpr ⟨operandsAttached,decide_eq_true (by resolve_refl)⟩

theorem decisionCoverage (link : attachedDecision rs = true) :
    (selectDecision rs).map Prod.fst = decisionSlots ∧ decisionSlots.Pairwise (· < ·) ∧
    (selectDecision rs).length = 494 := by
  have old := (Bool.and_eq_true_iff.mp link).1
  have profile := (Bool.and_eq_true_iff.mp old).1
  have labels := (of_decide_eq_true (Bool.and_eq_true_iff.mp profile).2).1
  have exactSlots : (selectDecision rs).map Prod.fst = decisionSlots := by
    simp only [selectDecision,decisionWith,List.append_nil,selectLimits,
      List.map_append,List.map_take,List.map_drop,labels]
    resolve_refl
  refine ⟨exactSlots,?_,?_⟩
  · simp only [decisionSlots,decisionSlotsWith,List.append_nil]
    simp only [List.pairwise_append,List.mem_append,List.mem_range'_1,
      List.mem_cons,List.not_mem_nil,or_false]
    repeat' first
      | apply And.intro
      | exact List.pairwise_lt_range'
      | (intro a ha b hb; omega)
      | decide +kernel
  · rw [← List.length_map (f := Prod.fst),exactSlots]
    decide +kernel

theorem restrictDecision (sat : Satisfied fs c rs) : Satisfied fs c (selectDecision rs) := by
  intro r hr
  apply sat
  simp only [selectDecision,decisionWith,List.append_nil,selectLimits,List.mem_append] at hr
  repeat' first | exact List.mem_of_mem_drop (List.mem_of_mem_take hr) | rcases hr with hr|hr

theorem decisionSupports (link : attachedDecision rs = true)
    (sat : Satisfied fs c (selectDecision rs)) :
    Satisfied fs c (selectOperands rs) ∧ Satisfied fs c decisionRows := by
  rw [← of_decide_eq_true (Bool.and_eq_true_iff.mp link).2]
  constructor <;> intro r hr <;> apply sat <;>
    simp only [selectDecision,decisionWith,List.append_nil,selectOperands,
      decisionCuts,Nat.sub_zero,List.mem_append] at hr ⊢ <;>
    grind only

theorem operandLimits {v : OperandBodies} (a : OperandAdmits s d v fs)
    (ol : attachedOperands rs = true) (old : Satisfied fs c (selectOperands rs)) :
    s.lower.eval c e0 e0 = -2147483648 ∧ s.upper.eval c e0 e0 = 2147483647 := by
  have vs := (supports (operandSupports ol old).1).2
  have vl := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ol).1).1
  have bs : Satisfied fs c (selectLimits rs) := fun r hr => vs r (List.mem_append_left _ hr)
  rw [of_decide_eq_true (Bool.and_eq_true_iff.mp vl).2] at bs
  exact limitsAt a.profile.order bs

/-- First derive the primitive read from the 487 rows without knowing
which arm is enabled. Only then use the seven comparison rows. -/
theorem decision {v : OperandBodies} {w : DecisionBodies} (a : DecisionAdmits s d v w fs)
    (link : attachedDecision rs = true) (sat : Satisfied fs c (selectDecision rs))
    (p : project fs c = some u) : PayloadEquations s d v c u ∧ Decided d v w c u := by
  obtain ⟨old,extra⟩ := decisionSupports link sat
  have ol := (Bool.and_eq_true_iff.mp link).1
  obtain ⟨eq,reads⟩ := operands a.operands ol old p
  have first := eq.first.symm.trans reads.guardRead
  obtain ⟨lo,hi⟩ := operandLimits a.operands ol old
  obtain ⟨inner,tested,num,flag⟩ := comparison a extra lo hi first
  change d.branch.eval c e0 e0 = false at flag
  rw [flag] at reads
  exact ⟨eq,first,inner,tested,num,flag,reads,eq.last.symm.trans reads.reload⟩

private def loadPair (p : Comparison) : Option CompareBodies := do
  return ⟨← loadBody p.x .lint,← loadBody p.y .lint,
    ← loadNamed p.a p.d,← loadNamed p.b (p.d+4)⟩

private def loadDecision : Option DecisionBodies := do
  return ⟨← loadPair inner,← loadPair outer,← loadBody resultArg .lint,
    ← body "_490_544!105" .int,← body "seq_1!141" .bool⟩

private theorem foundDecision : loadDecision.isSome = true := by decide +kernel

theorem decisionAdmitted : ∃ s d v w, DecisionAdmits s d v w model := by
  obtain ⟨s,d,v,a⟩ := operandsAdmitted
  refine ⟨s,d,v,loadDecision.get foundDecision,a,?_,?_⟩ <;> resolve_refl

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Proofs
