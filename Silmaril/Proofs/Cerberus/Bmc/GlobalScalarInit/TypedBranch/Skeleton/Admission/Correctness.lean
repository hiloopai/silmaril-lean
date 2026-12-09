module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.Check.Defs
import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.CatSource.Semantics.Thms
import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ReturnJoin.Semantics.Thms
import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.TargetBounds.Thms

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission

open GuardBinding.Semantics.Decision (wireName)

private theorem locationSound (v : SameLocation.Valuation) (i : SameLocation.Capture)
    (h : i.entries.all (fun k => ((SameLocation.formula i.ast 8 k.term).map
      (SameLocation.Formula.eval v)) == some true) = true) : SameLocation.Holds v i := by
  intro p mem
  simpa using List.all_eq_true.mp h p mem

theorem premiseSound (v : ReturnJoin.Valuation) (i : Inputs) (h : checkPremises v i = true) : premises v i := by
  simp only [checkPremises, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨guard,lo⟩,hi⟩,pointer⟩,location⟩,write⟩,rf⟩,cat⟩,ret⟩
  exact ⟨(GuardBinding.Semantics.holds_iff_check ..).2 guard, ⟨lo,hi⟩, pointer,
    locationSound _ _ location, write, rf, (CatSource.Semantics.holds_iff_check ..).2 cat, ret⟩

theorem admissionSound (s : Slice) (e : Enumerator.Capture) (it : Enumerator.Iteration) (i : Inputs)
    (t : Table) (h : check s e it i = some t) :
    premises t.valuation i ∧ agreesGraph t i.graph = true ∧ ReturnJoin.checkReadouts t.valuation i.ret = true := by
  unfold check at h
  split at h
  · simp at h
  · cases ht : certifiedTable s with
    | none => simp [ht] at h
    | some table =>
      rw [ht] at h
      change (if (agreesGraph table i.graph && agreesReturnConstants table i.ret) &&
        ReturnJoin.checkReadouts table.valuation i.ret && checkPremises table.valuation i
        then some table else none) = some t at h
      split at h
      · rename_i checks
        simp only [Option.some.injEq] at h
        subst t
        simp only [Bool.and_eq_true] at checks
        exact ⟨premiseSound _ _ checks.2, checks.1.1.1, checks.1.2⟩
      · simp at h

theorem admissionTable (s : Slice) (e : Enumerator.Capture) (it : Enumerator.Iteration) (i : Inputs)
    (t : Table) (h : check s e it i = some t) : certifiedTable s = some t := by
  unfold check at h
  split at h
  · simp at h
  · cases ht : certifiedTable s with
    | none => simp [ht] at h
    | some table =>
      rw [ht] at h
      change (if (agreesGraph table i.graph && agreesReturnConstants table i.ret) &&
        ReturnJoin.checkReadouts table.valuation i.ret && checkPremises table.valuation i
        then some table else none) = some t at h
      split at h
      · exact h
      · simp at h

theorem original (i : Inputs) (v : ReturnJoin.Valuation) (sat : premises v i) (c : ReturnJoin.Core i.ret)
    (selected : CatSource.Semantics.Selected v)
    (lo : v.rf.guard.int (wireName GuardBinding.Semantics.Decision.minName) ≤ 23)
    (hi : 23 ≤ v.rf.guard.int (wireName GuardBinding.Semantics.Decision.maxName)) :
    ReturnJoin.eval v i.ret i.ret.original = some (.loadedInt (.specified 23)) := by
  have h := sat.2.2.2.2.2.2.2
  simp only [ReturnJoin.satisfied, Bool.and_eq_true] at h
  have installed q (mem : q ∈ i.ret.slots) : ReturnJoin.eval v i.ret q.installed = some (.bool true) :=
    of_decide_eq_true (List.all_eq_true.mp h.1 q mem)
  exact ReturnJoin.original_of_selected v i.ret c selected lo hi
    (installed c.load c.slotsMem.2.2) (installed c.destruct c.slotsMem.2.1) (installed c.binding c.slotsMem.1)

variable {d : Dependencies.Capture} {m : MemoryAssertions.Capture} {tc : TypedBranch.Capture}
  {o : Observations} {first : Nat} {u : Upstream} {es : List Emission} {k : Certificate tc o first u es}

theorem checkedSourceAndReturn (a : Slice) (e : Enumerator.Capture) (it : Enumerator.Iteration)
    (i : Inputs) (t : Table) (ok : check a e it i = some t) {s : Dependencies.StaticActivity k d i.guard}
    {l : ExactRf.Linked s m i.rf} (ln : CatSource.Linked l i.cat) (rf : ExactRf.Semantics.Attributed l)
    (ptr : PointerSupport.Semantics.Attributed s m i.location i.pointer)
    (write : WritePayload.Semantics.Attributed k.shape m i.pointer i.write)
    (target : TargetBounds.Linked s m i.bounds) (compare : k.shape.body.compare = 17)
    (core : ReturnJoin.Core i.ret) :
    CatSource.Semantics.Selected t.valuation ∧
      ReturnJoin.eval t.valuation i.ret i.ret.original = some (.loadedInt (.specified 23)) := by
  have sat := (admissionSound a e it i t ok).1
  have all := sat
  rcases all with ⟨guard,setup,pnvi,loc,wr,rfSat,cat,_⟩
  have sel := CatSource.Semantics.selected ln rf ptr write target t.valuation cat rfSat pnvi wr loc setup guard compare
  have bounds := (target.forces t.valuation.rf.guard setup).1
  rcases bounds with ⟨lo,hi⟩
  have lo' : t.valuation.rf.guard.int (wireName GuardBinding.Semantics.Decision.minName) ≤ 23 := by
    rw [lo,target.minShape]
    decide
  have hi' : 23 ≤ t.valuation.rf.guard.int (wireName GuardBinding.Semantics.Decision.maxName) := by
    rw [hi,target.maxShape]
    decide
  exact ⟨sel,original i t.valuation sat core sel lo' hi'⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission
