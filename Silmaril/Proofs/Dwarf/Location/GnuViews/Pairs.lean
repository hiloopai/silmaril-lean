module

public import Silmaril.Dwarf.Location.GnuViews.Pairs.Defs
import Silmaril.Dwarf.Wire.Thms
import Silmaril.Proofs.Dwarf.Location.Pieces.Values
import Silmaril.Proofs.Dwarf.Location.Pieces.Model

public section

namespace Silmaril.Proofs.Dwarf.Location.GnuViews

open Silmaril.Dwarf Silmaril.Dwarf.Location Silmaril.Dwarf.Location.GnuViews
open Wire (Cursor)
open Pieces (bind_ok map_ok)

private theorem digits (c r : Cursor) (n : Nat) :
    Wire.uleb c = .ok (n, r) ↔ Location.ByteLists.lebDigits c n r := Wire.uleb_iff ..

theorem readPairs_iff (c : Cursor) (bs : Location.ByteLists.Blocks) (rs : List Row) :
    readPairs c bs = .ok rs ↔ Binds c bs rs := by
  constructor
  · induction bs generalizing c rs with
    | nil =>
      rw [readPairs]
      split
      · intro h; cases h; exact .done (by assumption)
      · intro h; cases h
    | cons block bs ih =>
      obtain ⟨⟨lo, hi⟩, expr⟩ := block
      simp only [readPairs, bind_ok, map_ok, Prod.exists, digits]
      rintro ⟨a, mid, ha, b, rest, hb, h⟩
      split at h
      · cases h
      simp only [bind_ok, pure, Except.pure, Except.ok.injEq] at h
      obtain ⟨tail, ht, rfl⟩ := h
      exact .pair ha hb (by assumption) (ih _ _ ht)
  · intro h
    induction h with
    | done endPos => simp [readPairs, endPos]
    | pair ha hb order _ ih =>
      simp [readPairs, (digits ..).mpr ha, (digits ..).mpr hb, order, ih,
        Except.mapError, bind, Except.bind, pure, Except.pure]

theorem projection {c : Cursor} {bs : Location.ByteLists.Blocks} {rs : List Row}
    (h : Binds c bs rs) : rs.map Row.block = bs := by
  induction h <;> simp_all [Row.block]

end Silmaril.Proofs.Dwarf.Location.GnuViews
