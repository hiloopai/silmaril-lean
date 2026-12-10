module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Defs
public import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Certificate
import Silmaril.Cerberus.Bmc.WitnessSmt.Thms

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Proofs
open Packet Relations Event WitnessSmt InstalledOrder

variable {s : Bodies} {fs : Table} {c : Extension} {rs : Rows} {u : View}

theorem valuesAttached : attachedValues allRows = true := by
  apply Bool.and_eq_true_iff.mpr
  exact ⟨attached,decide_eq_true (by resolve_refl)⟩

theorem valueCoverage (link : attachedValues rs = true) :
    (selectValues rs).map Prod.fst = 2 :: 18 :: slots ∧
    (selectValues rs).length = 302 ∧ (2 :: 18 :: slots).Pairwise (· < ·) := by
  obtain ⟨o,b⟩ := Bool.and_eq_true_iff.mp link
  rw [selectValues,of_decide_eq_true b,(of_decide_eq_true o).2]
  have len := congrArg List.length coverage.1
  simp only [List.length_map,coverage.2.1] at len
  rw [List.map_append,coverage.1,List.length_append,len]
  exact ⟨rfl,rfl,by decide +kernel⟩

theorem restrictValues (sat : Satisfied fs c rs) : Satisfied fs c (selectValues rs) := by
  intro r hr
  rcases List.mem_append.mp hr with h|h
  · apply sat
    rcases List.mem_append.mp h with h|h <;>
      exact List.mem_of_mem_drop (List.mem_of_mem_take h)
  · exact restrict sat r h

theorem interpreted (a : Admits s fs) (link : attachedOrder rs = true)
    (sat : Satisfied fs c (select rs)) (p : project fs c = some u)
    (i : Rank) (active : u.fixed.active i = true) (rd : (u.fixed.kind i).isRead = true) :
    ScalarAgreement (s.lower.eval c .e0 .e0) (s.upper.eval c .e0 .e0)
      (u.row i).payload (u.row (u.choices.rf i)).payload := by
  rw [(of_decide_eq_true link).2] at sat
  exact agreement ⟨a,sat⟩ (rows ⟨a,sat⟩ p) (edges a p) i active rd

private theorem limitsAt (a : Admits s fs) (sat : Satisfied fs c signedLimits) :
    s.lower.eval c .e0 .e0 = -2147483648 ∧ s.upper.eval c .e0 .e0 = 2147483647 := by
  have l : atF s signedLimits 0 = some (.eq (.call₀ s.lower) (.minus (.lit 2147483648))) := by
    resolve_refl
  have h : atF s signedLimits 1 = some (.eq (.call₀ s.upper) (.lit 2147483647)) := by
    resolve_refl
  exact ⟨(Complete.equality .int _ _).mp (atTruth a sat l),
    (Complete.equality .int _ _).mp (atTruth a sat h)⟩

theorem toOrder (sat : Satisfied fs c (selectValues rs)) : Satisfied fs c (select rs) :=
  fun r hr => sat r (List.mem_append_right _ hr)

theorem allows (a : Admits s fs) (link : attachedValues rs = true)
    (sat : Satisfied fs c (selectValues rs)) (p : project fs c = some u)
    (i : Rank) (active : u.fixed.active i = true) (rd : (u.fixed.kind i).isRead = true) :
    u.fixed.value.Allows i (u.choices.rf i) := by
  obtain ⟨o,b⟩ := Bool.and_eq_true_iff.mp link
  have bs : Satisfied fs c (selectLimits rs) := fun r hr => sat r (List.mem_append_left _ hr)
  rw [of_decide_eq_true b] at bs
  obtain ⟨l,h⟩ := limitsAt a bs
  have ag := interpreted a o (toOrder sat) p i active rd
  rw [l,h] at ag
  exact (allows_iff _ _ _).mpr ag

theorem holds (a : Admits s fs) (link : attachedValues rs = true)
    (sat : Satisfied fs c (selectValues rs)) (p : project fs c = some u)
    (profile : Profile u.fixed 0) : (script u.fixed).Holds (encode u.choices) := by
  have eqs := extract a (Bool.and_eq_true_iff.mp link).1 (toOrder sat) p
  exact ((encode_represents _).script_holds_iff _).mpr (passes profile eqs (allows a link sat p))

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Proofs
