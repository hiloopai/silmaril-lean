module

public import Silmaril.Dwarf.Package.Original.Defs
import Silmaril.Dwarf.Info.Thms

public section
namespace Silmaril.Proofs.Dwarf.Package.Original

open Silmaril.Dwarf Silmaril.Dwarf.Package
variable {b : Bundle} {r : UnitRow} {sections : Sections}

theorem original (h : b.matchesOriginal r sections) :
    r ∈ b.rows ∧ (b.localUnit r).SameBytes sections ∧
      (b.localUnit r).SameStrings sections := by
  simp only [Bundle.matchesOriginal, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine ⟨h.1.1, h.1.2, ?_⟩
  intro a ha
  have hs := h.2 a ha
  unfold Local.stringAgrees at hs
  split at hs
  · rename_i bs xs hp ho
    cases beq_iff_eq.mp hs
    exact ⟨_, Info.string_sound hp, Info.string_sound ho⟩
  · contradiction

end Silmaril.Proofs.Dwarf.Package.Original
