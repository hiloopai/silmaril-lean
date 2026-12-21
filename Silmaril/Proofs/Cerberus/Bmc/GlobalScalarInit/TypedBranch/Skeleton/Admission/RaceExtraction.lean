module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.Race.Extraction.Defs

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.Race.Extraction

open GuardBinding.Semantics.Decision (wireName)

theorem agreement {n : Nat} {η : Cat.Env n} {e : V ≃ Fin n} {p : Projected.Execution}
    {s : ClockJoint.Slice} {x : Extension} {r : Projected.Relation}
    (rel : p.relation "ub" (wireName "race") = some r) (h : check p s x r η e = true) :
    Agrees p s x r η e := by
  simp only [check, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hit, hsource⟩, hqueue⟩, hactive⟩, hord⟩, hfam⟩, hgrid⟩, hcells⟩, hreport⟩ := h
  refine ⟨hit, hsource, hqueue, hactive, hfam, rel, hord, hgrid, List.all_eq_true.mp hcells, ?_⟩
  cases hs : sourceReport η e s x with
  | none => simp [hs] at hreport
  | some source =>
    cases hr : r.returned with
    | none => simp [hs, hr] at hreport
    | some returned =>
      simp [hs, hr, Bool.and_eq_true] at hreport
      exact ⟨source, returned, rfl, rfl, hreport⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.Race.Extraction
