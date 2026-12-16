module

public import Silmaril.Dwarf.Location.GnuViews.Selection.Defs
import Silmaril.Dwarf.Location.Pieces.Thms
import Silmaril.Proofs.Dwarf.Location.Pieces.Model

public section

namespace Silmaril.Proofs.Dwarf.Location.GnuViews

open Silmaril.Dwarf Silmaril.Dwarf.Location Silmaril.Dwarf.Location.GnuViews
open Wire (Cursor)

theorem atView_iff (r : Row) (p : Point) :
    (r.atView p.view).Contains p.pc ↔ r.Contains p := by
  unfold Row.atView Span.Contains Row.Contains Point.Before Point.cut
  split <;> split <;> dsimp only <;> omega

theorem same_pc (r : Row) (p : Point) (same : r.first.pc = r.stop.pc) :
    r.Contains p ↔ p.pc = r.first.pc ∧ r.first.view ≤ p.view ∧ p.view < r.stop.view := by
  unfold Row.Contains Point.Before
  omega

theorem zero_pair (r : Row) (p : Point) (a : r.first.view = 0) (b : r.stop.view = 0) :
    r.Contains p ↔ r.block.1.Contains p.pc := by
  simp [← atView_iff, Row.block, Row.atView, Point.cut, a, b]

private theorem applies_iff (ls : Locals) (p : Point) (c : Cursor) :
    (ls.atView p.view).Applies p.pc c ↔ ls.Applies p c := by
  simp [Locals.atView, Location.Pieces.Locals.Applies, Locals.Applies, atView_iff]
  grind [atView_iff]

theorem select_iff (ls : Locals) (p : Point) (c : Cursor) :
    c ∈ ls.select p ↔ ls.Applies p c := by
  rw [Locals.select, Location.Pieces.select_iff, applies_iff]

theorem check_sound (ls : Locals) (context : Option Point) (frames : Locations)
    (scope : List Span) (m : Machine) (base fuel : Nat) (e : Expected)
    (ok : ls.check context frames scope m base fuel e = .ok true) :
    ∃ p, context = some p ∧ ls.TrueAt p frames scope m base fuel e := by
  cases context with
  | none => cases ok
  | some p =>
    simp only [Locals.check] at ok
    split at ok
    · cases ok
    split at ok
    · cases ok
    have pc : p.pc = m.pc := by grind
    have success := (Pieces.map_ok ..).mp ok
    have truth := Location.Pieces.checkAtPC_sound _ _ _ _ _ _ _ success
    refine ⟨p, rfl, pc, by omega, ?_⟩
    simp only [Location.Pieces.AtPC, ← pc, applies_iff] at truth
    simpa only [pc, Locals.atView] using truth

end Silmaril.Proofs.Dwarf.Location.GnuViews
