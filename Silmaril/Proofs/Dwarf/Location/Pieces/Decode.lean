module

public import Silmaril.Dwarf.Location.Pieces.Decode.Defs
import Silmaril.Proofs.Dwarf.Location.Pieces.Model
import Silmaril.Proofs.Dwarf.Location.Pieces.Values
import Silmaril.Dwarf.Location.Control.Thms
import Silmaril.Dwarf.Wire.Thms

public section

namespace Silmaril.Proofs.Dwarf.Location.Pieces

open Silmaril.Dwarf Silmaril.Dwarf.Location Silmaril.Dwarf.Location.Pieces
open Wire (Cursor)

private theorem split_spec (ctx : Context) (n : Nat) (c : Cursor) (r : Run)
    (h : splitRun ctx n c = .ok r) : Splits ctx c r := by
  induction n generalizing c r with
  | zero => cases h
  | succ n ih =>
    rw [splitRun] at h
    split at h
    · cases h; exact .done (by assumption)
    · simp only [bind_ok, map_ok] at h
      obtain ⟨⟨k, rest⟩, read, h⟩ := h
      cases k with
      | inr => cases h; exact .piece read
      | inl =>
        simp only [bind_ok, pure, Except.pure, Except.ok.injEq] at h
        obtain ⟨tail, ht, rfl⟩ := h
        exact .next read (ih _ _ ht)

private theorem sub_spec (c b : Cursor) (stop : Nat) (h : subblock c stop = .ok b) :
    SliceOf c stop b := by
  unfold subblock at h
  split at h
  · cases h
  · simp only [bind_ok, map_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨⟨chunk, rest⟩, ht, rfl⟩ := h
    have part := (Wire.take_iff ..).mp ht
    have := rest.bounded
    grind [Wire.Partition, Wire.Advanced, SliceOf]

private theorem compile_spec (ctx : Context) (c : Cursor) (r : Run) (src : Source)
    (h : compile ctx c r = .ok src) : Compiled ctx c r src := by
  unfold compile at h
  split at h
  · simp only [bind_ok] at h
    obtain ⟨b, hb, p, hp, h⟩ := h
    split at h
    · cases h
      obtain ⟨size, stop, code⟩ := Control.readProgram_spec _ _ _ hp
      exact ⟨rfl, by assumption, size, b, sub_spec _ _ _ hb, stop, code⟩
    · cases h
  · simp only [bind_ok, map_ok] at h
    obtain ⟨b, hb, d, hd, h⟩ := h
    cases d <;> cases h
    exact ⟨b, sub_spec _ _ _ hb, hd⟩

private theorem fragments_spec (ctx : Context) (n : Nat) (c : Cursor) (r : Run)
    (fs : List Fragment) (hs : Splits ctx c r) (h : readFragments ctx n c r = .ok fs) :
    fs ≠ [] ∧ Composite ctx c fs := by
  induction n generalizing c r fs with
  | zero => cases h
  | succ n ih =>
    rw [readFragments] at h
    cases hd : r.delimiter with
    | none => rw [hd] at h; cases h
    | some pair =>
      obtain ⟨bits, off⟩ := pair
      simp only [hd] at h
      by_cases hw : 0 < bits ∧ bits ≤ maxBits
      · simp only [ite_eq_left hw, bind_ok] at h
        obtain ⟨src, hc, ht⟩ := h
        have expr := compile_spec _ _ _ _ hc
        split at ht
        · cases ht
          exact ⟨by simp, .next hs hd hw expr (.done (by assumption))⟩
        · simp only [bind_ok, pure, Except.pure, Except.ok.injEq] at ht
          obtain ⟨run, hr, tail, ht, rfl⟩ := ht
          exact ⟨by simp, .next hs hd hw expr (ih _ _ _ (split_spec _ _ _ _ hr) ht).2⟩
      · simp [hw] at h

theorem readLocal_spec (ctx : Context) (c : Cursor) (l : Local) (h : readLocal ctx c = .ok l) :
    Parsed ctx c l := by
  unfold readLocal at h
  by_cases big : c.remaining > 1024
  · simp [big] at h
  simp only [ite_eq_right big, bind_ok] at h
  obtain ⟨r, hr, h⟩ := h
  have hs := split_spec _ _ _ _ hr
  cases hd : r.delimiter with
  | none =>
    simp only [hd, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨src, hc, rfl⟩ := h
    exact ⟨by omega, rfl, r, hs, hd, compile_spec _ _ _ _ hc⟩
  | some =>
    simp only [hd, bind_ok] at h
    obtain ⟨fs, hf, h⟩ := h
    split at h
    · cases h
      obtain ⟨ne, composite⟩ := fragments_spec _ _ _ _ _ hs hf
      exact ⟨by omega, rfl, ne, by assumption, composite⟩
    · cases h

end Silmaril.Proofs.Dwarf.Location.Pieces
