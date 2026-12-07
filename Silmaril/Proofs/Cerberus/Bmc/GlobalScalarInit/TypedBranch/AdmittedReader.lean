module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.Reader.Defs

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission

open ExactRf.Semantics

variable {tc : TypedBranch.Capture} {o : Observations} {first : Nat} {u : Upstream}
  {es : List Emission} {k : Certificate tc o first u es} {d : Dependencies.Capture}
  {i : Inputs} {s : Dependencies.StaticActivity k d i.guard} {m : MemoryAssertions.Capture}

theorem readerProof (l : ReaderLinks s m) {a : Slice} {e : Enumerator.Capture}
    {it : Enumerator.Iteration} {t : Table} (ok : check a e it i = some t)
    {p : Projected.Capture} {sk : Branch.SkeletonV1.Capture}
    (projection : Projected.check p e i.cat d sk = true)
    (pair : (i.graph,it) ∈ p.executions.zip e.iterations) : ReaderResult l t := by
  obtain ⟨selected, returned⟩ := sourceAndReturn a e it i t ok l.cat l.rf l.pointer l.write l.target l.compare l.ret
  have sat := (sound a e it i t ok).1.2.2.2.2.2.1
  have guard := l.guardLoad.realizes_of_clause i.rf t.valuation.rf (l.rf.exactTerms.2.2 0).1 (sat.2 0).1
  have result := l.resultLoad.realizes_of_clause i.rf t.valuation.rf (l.rf.exactTerms.2.2 1).1 (sat.2 1).1
  obtain ⟨yes⟩ := Projected.eventGuard_of_check projection pair 3
  obtain ⟨no⟩ := Projected.eventGuard_of_check projection pair 4
  refine ⟨selected, ?_, ?_, ⟨yes,no,?_,?_⟩, returned⟩
  · simpa only [selected.guardValue] using guard.2.1
  · simpa only [selected.resultValue] using result.2.1
  · exact (yes.evalGuard t.valuation.rf).trans (congrArg (some ∘ Value.bool) selected.yesActive)
  · exact (no.evalGuard t.valuation.rf).trans (congrArg (some ∘ Value.bool) selected.noInactive)

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission
