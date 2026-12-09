module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.RfWindow.Defs
import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.Thms

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.RfWindow

open ExactRf.Semantics (Read readEvent evalTerm)

private theorem selectedTerm {rf : ExactRf.Capture} {r : Read} {p : MemoryAssertions.Assertion}
    (h : entry rf r = some p) : ExactRf.Semantics.term rf "rf" (readEvent r) = some p.term := by
  unfold entry at h
  obtain ⟨xs, hs, hp⟩ := Option.bind_eq_some_iff.mp h
  simp [ExactRf.Semantics.term, hs, hp]

theorem replay (v : ExactRf.Semantics.Valuation) (a : Algebra) (rf : ExactRf.Capture)
    (s : Slice) (en : Enumerator.Capture) (it : Enumerator.Iteration)
    (ok : check v a rf s en it = true) (source : ExactRf.Semantics.Holds v rf) : Holds a rf s en it := by
  intro r
  have checked := (Bool.and_eq_true_iff.mp ok).2
  have hr := List.all_eq_true.mp checked r (List.mem_finRange r)
  cases h : entry rf r with
  | none => simp [h] at hr
  | some p =>
    simp only [h, Option.any_some, Bool.and_eq_true] at hr
    have hv := (source.2 r).2
    simp only [evalTerm, selectedTerm h, Option.bind_some] at hv
    exact ⟨p, rfl, hr.1, transport hr.2 hv⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.RfWindow
