module

public import Silmaril.Dwarf.Location.Defs
import Silmaril.Proofs.Dwarf.Location.Ranges
import Silmaril.Dwarf.Wire.Thms

public section

namespace Silmaril.Proofs.Dwarf.Location

open Silmaril.Dwarf Silmaril.Dwarf.Location

theorem addressAt_spec (size : Size) (entries : Wire.Cursor) (i x : Nat)
    (h : addressAt size entries i = some x) :
    ∃ c rest, c.data = entries.data ∧ c.limit = entries.limit ∧
      c.pos = entries.pos + i * size.bytes ∧ Wire.Field .little size.bytes c x rest := by
  unfold addressAt at h
  cases hs : seek entries (entries.pos + i * size.bytes) with
  | error e => simp [Except.toOption, hs] at h
  | ok c =>
    cases hu : Wire.uint .little size.bytes c with
    | error e => simp [Except.toOption, hs, hu] at h
    | ok pair =>
      obtain ⟨y, rest⟩ := pair
      simp [Except.toOption, hs, hu] at h
      subst y
      refine ⟨c, rest, ?_⟩
      have hf := (Wire.uint_iff ..).mp hu
      unfold seek at hs
      split at hs
      · cases Except.ok.inj hs
        exact ⟨rfl, rfl, rfl, hf⟩
      · cases hs

private theorem seek_spec (c : Wire.Cursor) (pos : Nat) (out : Wire.Cursor)
    (h : seek c pos = .ok out) :
    out.data = c.data ∧ out.limit = c.limit ∧ c.pos ≤ out.pos ∧ out.pos < c.limit ∧
      out.pos = pos := by
  unfold seek at h
  split at h
  · cases Except.ok.inj h; grind
  · cases h

theorem resolve_spec (t : Table) (ref : ListRef) (out : Wire.Cursor)
    (h : t.resolve ref = .ok out) :
    out.data = t.lists.data ∧ out.limit = t.lists.limit ∧
      t.lists.pos ≤ out.pos ∧ out.pos < t.lists.limit ∧ t.Targets ref out.pos := by
  cases ref with
  | direct off =>
    simp only [Table.resolve] at h
    split at h
    · cases h
    · have := seek_spec _ _ _ h
      simp only [Table.Targets]
      grind
  | indexed base i =>
    simp only [Table.resolve] at h
    split at h
    · cases h
    split at h
    · cases h
    cases hc : seek t.offsets (base.value + i * t.format.offsetSize) with
    | error err => simp [hc, bind, Except.bind] at h
    | ok c =>
      cases hu : Wire.uint .little t.format.offsetSize c with
      | error err => simp [hc, fixed, field, hu, Except.mapError, bind, Except.bind] at h
      | ok pair =>
        obtain ⟨delta, rest⟩ := pair
        simp [hc, fixed, field, hu, Except.mapError, bind, Except.bind] at h
        obtain ⟨hd, hl, below, above, pos⟩ := seek_spec _ _ _ h
        obtain ⟨d, l, _, _, atSlot⟩ := seek_spec _ _ _ hc
        exact ⟨hd, hl, below, above, by grind, by grind, c, delta, rest,
          d, l, atSlot, (Wire.uint_iff ..).mp hu, pos⟩

theorem decodeRanges_valid (ctx : Context) (sectionBytes : Wire.Cursor) (ref : ListRef)
    (initial : Option Nat) (rs : List Span)
    (h : decodeRanges ctx sectionBytes ref initial = .ok rs) : ValidRanges ctx.size rs := by
  unfold decodeRanges at h
  cases hc : listStart ctx .ranges sectionBytes ref with
  | error e => simp [hc, bind, Except.bind] at h
  | ok c =>
    cases hr : readSpans ctx initial c with
    | error e => simp [hc, hr, bind, Except.bind] at h
    | ok pair =>
      obtain ⟨xs, tail⟩ := pair
      simp [hc, hr, bind, Except.bind, pure, Except.pure] at h
      split at h
      · cases Except.ok.inj h
        exact (validRanges_iff ..).mp (by assumption)
      · cases h

theorem decodePlan_iff (ctx : Context) (initial : Option Nat) (frame localClaim : Claim)
    (p : Plan) :
    decodePlan ctx initial frame localClaim = .ok p ↔
      ctx.size = p.size ∧ frame.resolve ctx initial = .ok p.frames ∧
      localClaim.resolve ctx initial = .ok p.locals := by
  unfold decodePlan
  cases p
  cases frame.resolve ctx initial <;> cases localClaim.resolve ctx initial <;>
    simp [bind, Except.bind, pure, Except.pure]

end Silmaril.Proofs.Dwarf.Location
