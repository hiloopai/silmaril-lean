module

public import Silmaril.Dwarf.Location.Sections.Defs

public section

namespace Silmaril.Proofs.Dwarf.Location

open Silmaril.Dwarf Silmaril.Dwarf.Location

private theorem read_ok {α β : Type} {read : DecodeM α} {next : α → DecodeM β}
    {c : Wire.Cursor} {out : β × Wire.Cursor} :
    (read >>= next) c = .ok out ↔ ∃ a rest, read c = .ok (a, rest) ∧ next a rest = .ok out := by
  unfold bind StateT.instMonad StateT.bind
  cases h : read c with
  | error e => simp [bind, Except.bind, h]
  | ok p => cases p; simp [bind, Except.bind, h, and_assoc]

private theorem go_valid (ctx : Context) (fuel : Nat) (base : Option Nat)
    (entries : List Binding) (fallback : Option Description) (c rest : Wire.Cursor)
    (ls : Locations) (prior : ValidLocations ctx.size ⟨entries, fallback⟩)
    (h : readLocations.go ctx fuel base entries fallback c = .ok (ls, rest)) :
    ValidLocations ctx.size ls := by
  induction fuel generalizing base entries fallback c with
  | zero => rw [readLocations.go] at h; cases h
  | succ n ih =>
    rw [readLocations.go, read_ok] at h
    obtain ⟨entry, next, _, h⟩ := h
    cases entry with
    | stop =>
      cases h
      simpa [ValidLocations] using prior
    | base a => exact ih _ _ _ _ prior h
    | defaultLoc =>
      dsimp only at h
      split at h
      · cases h
      · rw [read_ok] at h
        obtain ⟨d, tail, _, h⟩ := h
        exact ih base entries (some d) tail prior h
    | bounded lo hi =>
      dsimp only at h
      rw [read_ok] at h
      obtain ⟨r, mid, hs, h⟩ := h
      rw [read_ok] at h
      obtain ⟨d, tail, _, h⟩ := h
      unfold checkedSpan at hs
      split at hs
      · cases hs
        apply ih _ _ _ _ _ h
        unfold ValidLocations at *
        split <;> simp_all
      · cases hs

theorem decodeLocations_valid (ctx : Context) (sectionBytes : Wire.Cursor) (ref : ListRef)
    (initial : Option Nat) (ls : Locations)
    (h : decodeLocations ctx sectionBytes ref initial = .ok ls) : ValidLocations ctx.size ls := by
  unfold decodeLocations at h
  cases hc : listStart ctx .locations sectionBytes ref with
  | error e => simp [hc, bind, Except.bind] at h
  | ok c =>
    cases hr : readLocations ctx initial c with
    | error e => simp [hc, hr, bind, Except.bind] at h
    | ok pair =>
      obtain ⟨xs, tail⟩ := pair
      simp [hc, hr, bind, Except.bind, pure, Except.pure] at h
      subst xs
      exact go_valid ctx c.remaining initial [] none c tail ls (by simp [ValidLocations]) hr

end Silmaril.Proofs.Dwarf.Location
