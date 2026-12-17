module

public import Silmaril.Dwarf.Info.GnuViews.Defs
import Silmaril.Dwarf.Info.Traversal.Thms

public section
namespace Silmaril.Proofs.Dwarf.Info.GnuViews

open Silmaril.Dwarf Silmaril.Dwarf.Info Silmaril.Dwarf.Info.GnuViews

variable {h : Header} {d : Die} {a : Attribute} {x : Pair} {us : List DebugUnit}

theorem project_iff : project h d a = some x ↔ Applies h d a x := by
  simp only [project, Option.filter_eq_some_iff, decide_eq_true_eq]
  refine ⟨And.right, fun proof => ⟨?_, proof⟩⟩
  obtain ⟨_, _, _, _, _, _, rfl, found, _⟩ := proof
  cases x <;> simp [candidate, Pair.source, Pair.companion] at found ⊢ <;> simp [found]

theorem pair_members (ok : Applies h d a x) :
    x.source ∈ d.attrs ∧ x.companion ∈ d.attrs ∧
      x.source.reference? = none ∧ x.companion.reference? = none := by
  obtain ⟨_, _, _, _, _, mem, rfl, found, _⟩ := ok
  refine ⟨mem, List.mem_of_find?_eq_some found, ?_⟩
  cases x <;> exact ⟨rfl, rfl⟩

theorem check_iff : check us ↔ Applicable us := by
  simp only [check, List.all_eq_true, Applicable]
  constructor
  · intro all u hu d hd a ha name
    have hit := all u hu d hd a ha
    simp only [name, ↓reduceIte, Option.isSome_iff_exists, project_iff] at hit
    exact hit
  · intro all u hu d hd a ha
    split
    · rename_i name
      obtain ⟨x, pair⟩ := all u hu d hd a ha name
      exact Option.isSome_iff_exists.mpr ⟨x, project_iff.mpr pair⟩
    · rfl

variable {e : Wire.Endian} {src : Sections} {obj : Nat} {sp : Space} {idx : Traversal.Index}

theorem decode_iff : GnuViews.decode e src obj sp = .ok idx ↔
    Traversal.decode .gnuViews e src obj sp = .ok idx ∧ Applicable idx.units := by
  unfold GnuViews.decode
  cases Traversal.decode .gnuViews e src obj sp with
  | error => simp
  | ok result =>
    by_cases eq : result = idx
    · subst result; simp [check_iff]
    · simp [eq]; split <;> simp [eq]

theorem complete (ok : GnuViews.decode e src obj sp = .ok idx) :
    Traversal.Complete .gnuViews e src obj sp idx ∧
      ∀ alt, Traversal.Complete .gnuViews e src obj sp alt → Applicable alt.units := by
  obtain ⟨decoded, applies⟩ := decode_iff.mp ok
  have trace := Traversal.decode_complete decoded
  exact ⟨trace, fun _ other => Traversal.complete_unique trace other ▸ applies⟩

end Silmaril.Proofs.Dwarf.Info.GnuViews
