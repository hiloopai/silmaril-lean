module

public import Silmaril.Cerberus.Bmc.Cat.Closure.Rank.Thms
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Defs

public section
namespace Silmaril.BmcOrdinaryVerdictProofs

open Silmaril.Cerberus.Bmc Cat
open GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts

theorem checkedRank {m : Matrix GlobalScalarInit.Branch.Rows} {rank : V → Option Int}
    (ok : checkRank m rank = true) (a : V) : ¬ Relation.TransGen m.Holds a a := by
  apply Matrix.noCycle_of_partialRank m rank _ a
  intro i j edge
  have mem (b : V) : b ∈ vertices GlobalScalarInit.Branch.Rows := List.mem_ofFn.mpr ⟨b,rfl⟩
  have h := List.all_eq_true.mp (List.all_eq_true.mp ok i (mem i)) j (mem j)
  simp only [Matrix.Holds] at edge
  simp only [edge, Bool.not_true, Bool.false_or] at h
  cases hx : rank i with
  | none => simp [strictEdge, hx] at h
  | some x =>
    cases hy : rank j with
    | none => simp [strictEdge, hx, hy] at h
    | some y => exact ⟨x,y,rfl,rfl,by simpa [strictEdge, hx, hy] using h⟩

open GlobalScalarInit GlobalScalarInit.TypedBranch.Skeleton
open Admission

theorem checkedValuesRank {c : CatSource.Capture} {t : Table} {r : HbProjection.Readouts}
    {q : CohProjection.Comparison} {v : Readouts} (ok : checkValues c t r q v = true) :
    checkRank (sbRf r q) v.rank = true := by
  unfold checkValues at ok
  split at ok
  · split at ok
    · split at ok
      · change (checkRank (sbRf r q) v.rank && _ && _) = true at ok
        exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
      · contradiction
    · contradiction
  · contradiction

variable {tc : TypedBranch.Capture} {o : Observations} {first : Nat} {u : Upstream} {es : List Emission}
  {k : Certificate tc o first u es} {d : Dependencies.Capture} {g : TypedBranch.GuardBinding.Capture}
  {sa : Dependencies.StaticActivity k d g} {m : MemoryAssertions.Capture} {rf : ExactRf.Capture}

theorem valuesOfCheck (l : ExactRf.Linked sa m rf) (c : CatSource.Capture) (en : Enumerator.Capture)
    (it : Enumerator.Iteration) (s : Slice) (i : Inputs) (t : Table) (r : HbProjection.Readouts)
    (v : Readouts) (q : CohProjection.Comparison) (built : CohProjection.prepare (catView c) i.graph t r = some q)
    (ok : OrdinaryVerdicts.check l c en it s i t r v = true) : checkValues (catView c) t r q v = true := by
  unfold OrdinaryVerdicts.check at ok
  rw [built] at ok
  exact (Bool.and_eq_true_iff.mp ok).2

end Silmaril.BmcOrdinaryVerdictProofs
