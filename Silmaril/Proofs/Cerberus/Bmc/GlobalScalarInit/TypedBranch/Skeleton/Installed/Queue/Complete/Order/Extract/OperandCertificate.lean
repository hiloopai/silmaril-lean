module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Defs
public import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Operands

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Proofs
open Packet Relations Event WitnessSmt InstalledOrder

variable {s : Bodies} {d : SiteBodies} {fs : Table} {c : Extension} {rs : Rows} {u : View}

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem operandsAttached : attachedOperands allRows = true :=
  Bool.and_eq_true_iff.mpr ⟨profileAttached,decide_eq_true (by resolve_refl)⟩

theorem operandCoverage (link : attachedOperands rs = true) :
    (selectOperands rs).map Prod.fst = operandSlots ∧ operandSlots.Pairwise (· < ·) ∧
    (selectOperands rs).length = 487 := by
  have profile := (Bool.and_eq_true_iff.mp link).1
  have labels := (of_decide_eq_true (Bool.and_eq_true_iff.mp profile).2).1
  have exactSlots : (selectOperands rs).map Prod.fst = operandSlots := by
    simp only [selectOperands,selectLimits,List.map_append,List.map_take,List.map_drop,labels]
    resolve_refl
  refine ⟨exactSlots,?_,?_⟩
  · simp only [operandSlots,List.pairwise_append,List.mem_append,List.mem_range'_1,
      List.mem_cons,List.not_mem_nil,or_false]
    repeat' first
      | apply And.intro
      | exact List.pairwise_lt_range'
      | (intro a ha b hb; omega)
      | decide +kernel
  · rw [← List.length_map (f := Prod.fst),exactSlots]
    decide +kernel

theorem restrictOperands (sat : Satisfied fs c rs) : Satisfied fs c (selectOperands rs) := by
  intro r hr
  apply sat
  simp only [selectOperands,selectLimits,List.mem_append] at hr
  repeat' first | exact List.mem_of_mem_drop (List.mem_of_mem_take hr) | rcases hr with hr|hr

theorem operandSupports (link : attachedOperands rs = true)
    (sat : Satisfied fs c (selectOperands rs)) :
    Satisfied fs c (selectProfile rs) ∧ Satisfied fs c operandRows := by
  rw [← of_decide_eq_true (Bool.and_eq_true_iff.mp link).2]
  constructor <;> intro r hr <;> apply sat <;>
    simp only [selectOperands,selectProfile,selectLinks,operandCuts,List.mem_append] at hr ⊢ <;>
    grind only

theorem operands {v : OperandBodies} (a : OperandAdmits s d v fs) (link : attachedOperands rs = true)
    (sat : Satisfied fs c (selectOperands rs)) (p : project fs c = some u) :
    PayloadEquations s d v c u ∧ ReaderValues u (d.branch.eval c e0 e0) := by
  obtain ⟨ps,extra⟩ := operandSupports link sat
  exact derive a (Bool.and_eq_true_iff.mp link).1 ps extra p

def loadBody (x : Silmaril.Logic.Smt.SE) (t : Ty) : Option (Term t) := do
  let .atom name := x | none
  body name t

def loadNamed (x : Silmaril.Logic.Smt.SE) (d : Nat) : Option Conversion := do
  return ⟨← loadBody x .int,← loadBody (delta d) .int,
    ← loadBody (remVar (d+1)) .int,← loadBody (delta (d+2)) .int,
    ← loadBody (remVar (d+3)) .int⟩

private def loadConversion (k : Nat) := loadNamed (nVar k) (k+1)

private def loadOperands : Option OperandBodies := do
  return ⟨← loadBody firstLoad .lint,← loadBody lastLoad .lint,
    ← loadBody initArg .lint,← loadBody unsigned .bool,
    ← loadConversion 513,← loadConversion 548,← loadConversion 560⟩

private theorem foundOperands : loadOperands.isSome = true := by decide +kernel

theorem operandsAdmitted : ∃ s d v, OperandAdmits s d v model := by
  obtain ⟨s,d,a⟩ := profileAdmitted
  refine ⟨s,d,loadOperands.get foundOperands,a,?_,?_⟩ <;> resolve_refl

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Proofs
