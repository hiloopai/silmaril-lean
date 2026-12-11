module

public import Silmaril.Logic.Lem.Reconstruction.Whole.Supplement.Defs

public section
namespace Silmaril.Logic.Lem.Reconstruction.Whole.Supplement.Proofs
open Elaboration
variable {t : Surface.Target} {r : Rules}

theorem nominal (g : Datatype.Adapter.Prepared) (want : Key → Bool) :
    PreservesHeaders r ((Recursion.Nominal.Mutual.Written.rules g r.target want).union r rfl) := by
  rintro _ _ d _ _ form ((no | direct) | ⟨cs, step | std⟩)
  · exact no.elim
  · exact .inl direct
  · obtain ⟨x, _⟩ := step
    obtain ⟨_, eq, _⟩ := x.site
    simp [eq, header] at form
  · exact .inr ⟨cs, std⟩

theorem mapped (level : String → Nat) :
    PreservesHeaders r ((Indreln.Source.Mapped.policy r.target level).union r rfl) := by
  rintro _ _ d _ _ form ((nested | direct) | ⟨cs, no | std⟩)
  · obtain ⟨_, _, _, _, _, _, _, eq, _⟩ := nested
    simp [eq, header] at form
  · exact .inl direct
  · exact no.elim
  · exact .inr ⟨cs, std⟩

variable (a : Standard.Prepared t) (back : PreservesHeaders a.rules r) {w : World} {s : Scope} {p : Publication}

include back in
theorem numeric {d} (hr : w.rules = some r) (i : CheckedInstallation w s d p)
    (h : Numeric.Source.Whole.site d p) : Numeric.Source.Whole.Ready t a.types i.extension s d p := by
  have seen : header d.val := by unfold Numeric.Source.Whole.site at h; split at h <;> simp_all [header]
  exact Numeric.Source.Whole.of_standard a i.extension
    (back _ _ _ _ _ seen (Datatype.Source.Whole.rule hr i.justified)) h

include back in
theorem datatype {l ds} (hr : w.rules = some r) (i : CheckedInstallation w s ⟨l, .types ds⟩ p)
    (path : s.path ≠ ["Num"] ∧ s.path ≠ ["Machine_word"]) :
    ∃ x : Installation (Datatypes.contract a.groups) i.extension s ⟨l, .types ds⟩ p, Datatypes.law a.groups x := by
  refine Datatypes.certificate _ (a.datatypeDecl
    (back _ _ _ _ _ rfl (Datatype.Source.Whole.rule hr i.justified)) ?_ (fun h => (path.2 h).elim))
  intro x c _ h
  cases h with | intro eq => exact path.1 eq

end Silmaril.Logic.Lem.Reconstruction.Whole.Supplement.Proofs
