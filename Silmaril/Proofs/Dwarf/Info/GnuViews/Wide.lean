module

public import Silmaril.Dwarf.Info.GnuViews.Wide.Defs
import Silmaril.Dwarf.Info.Traversal.Thms
import Silmaril.Proofs.Dwarf.Info.GnuViews.Pairs
import Silmaril.Proofs.Dwarf.Info.GnuViews.Widths

public section
namespace Silmaril.Proofs.Dwarf.Info.GnuViews.Wide

open Silmaril.Dwarf Silmaril.Dwarf.Info Silmaril.Dwarf.Info.GnuViews.Wide

variable {h : Header} {d : Die} {a : Attribute} {x : Pair} {us : List DebugUnit}

theorem project_iff : project h d a = some x ↔ Applies h d a x := by
  simp only [project, Option.filter_eq_some_iff, decide_eq_true_eq]
  refine ⟨And.right, fun proof => ⟨?_, proof⟩⟩
  cases x with
  | locations off loc =>
    have old := GnuViews.project_iff.mpr proof
    have hit := (Option.filter_eq_some_iff.mp old).1
    simp [candidate, hit]
  | inlineEntry w n pc =>
    obtain ⟨_, _, _, _, _, _, rfl, found, _⟩ := proof
    have form : GnuViews.Width.ofForm w.form = some w := ofForm_iff.mpr rfl
    simp [candidate, GnuViews.candidate, found, form]

theorem project_lift {old : GnuViews.Pair} :
    project h d a = some (Pair.lift old) ↔ GnuViews.project h d a = some old := by
  rw [project_iff, GnuViews.project_iff]
  cases old <;> rfl

theorem pair_members (ok : Applies h d a x) :
    x.source ∈ d.attrs ∧ x.companion ∈ d.attrs ∧
      x.source.reference? = none ∧ x.companion.reference? = none := by
  cases x with
  | locations off loc => exact GnuViews.pair_members ok
  | inlineEntry w n pc =>
    obtain ⟨_, _, _, _, _, mem, rfl, found, _⟩ := ok
    refine ⟨mem, List.mem_of_find?_eq_some found, ?_, rfl⟩
    cases w <;> rfl

theorem check_iff : check us ↔ Applicable us := by
  simp [check, Applicable, Option.isSome_iff_exists, project_iff]
  grind

theorem check_extends (ok : GnuViews.check us) : check us := by
  apply check_iff.mpr
  intro u hu d hd a ha name
  obtain ⟨x, applies⟩ := GnuViews.check_iff.mp ok u hu d hd a ha name
  exact ⟨Pair.lift x, project_iff.mp (project_lift.mpr (GnuViews.project_iff.mpr applies))⟩

variable {e : Wire.Endian} {src : Sections} {obj : Nat} {sp : Space} {idx : Traversal.Index}

theorem decode_iff : GnuViews.Wide.decode e src obj sp = .ok idx ↔
    Traversal.decode .gnuViewsWide e src obj sp = .ok idx ∧ Applicable idx.units := by
  unfold GnuViews.Wide.decode
  cases Traversal.decode .gnuViewsWide e src obj sp with
  | error => simp
  | ok result =>
    by_cases eq : result = idx
    · subst result; simp [check_iff]
    · simp [eq]; split <;> simp [eq]

theorem complete (ok : GnuViews.Wide.decode e src obj sp = .ok idx) :
    Traversal.Complete .gnuViewsWide e src obj sp idx ∧
      ∀ alt, Traversal.Complete .gnuViewsWide e src obj sp alt → Applicable alt.units := by
  obtain ⟨decoded, applies⟩ := decode_iff.mp ok
  have trace := Traversal.decode_complete decoded
  exact ⟨trace, fun _ other => Traversal.complete_unique trace other ▸ applies⟩

end Silmaril.Proofs.Dwarf.Info.GnuViews.Wide
