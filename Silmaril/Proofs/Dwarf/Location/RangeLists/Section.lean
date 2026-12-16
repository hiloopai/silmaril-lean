module

public import Silmaril.Dwarf.Location.RangeLists.Section.Defs
import Silmaril.Dwarf.Tables.Thms
import Silmaril.Proofs.Dwarf.Location.Pieces.Values

public section

namespace Silmaril.Proofs.Dwarf.Location.RangeLists

open Silmaril.Dwarf Silmaril.Dwarf.Location Silmaril.Dwarf.Location.RangeLists

theorem sectionCursor_iff (sections : Sections) (kind : ListKind) (v : Version)
    (fmt : Wire.Format) (ref : ListRef) (c : Wire.Cursor) :
    sectionCursor sections kind v fmt ref = .ok c ↔ Origin sections kind v fmt ref c := by
  unfold sectionCursor Origin
  dsimp only
  by_cases id : (coordinate ref).sectionId = kind.sectionId v
  · simp only [id, ne_eq, not_true_eq_false, ↓reduceIte, true_and]
    cases v with
    | v4 => cases sections (kind.sectionId .v4) <;> simp [eq_comm]
    | v5 =>
      have supported : Tables.lengthPrefixed (kind.sectionId .v5) = true := by
        cases kind <;> decide
      simp only [Pieces.bind_ok, pure, Except.pure, Except.ok.injEq, Tables.locate_iff,
        Tables.Target.matches, decide_eq_true_eq, id, supported, true_and]
      grind
  · simp [id]

end Silmaril.Proofs.Dwarf.Location.RangeLists
