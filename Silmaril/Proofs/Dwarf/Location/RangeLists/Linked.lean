module

public import Silmaril.Dwarf.Location.RangeLists.Defs
import Silmaril.Proofs.Dwarf.Location.RangeLists.Boundary
import Silmaril.Proofs.Dwarf.Location.RangeLists.Grammar
import Silmaril.Proofs.Dwarf.Location.Ranges
import Silmaril.Proofs.Dwarf.Location.Pieces.Values
import Silmaril.Dwarf.Location.Pieces.Thms

public section

namespace Silmaril.Proofs.Dwarf.Location.RangeLists

open Silmaril.Dwarf Silmaril.Dwarf.Location Silmaril.Dwarf.Location.RangeLists
open Pieces (bind_ok)

theorem ranges_iff (s : Input) (ref : ListRef) (rs : List Span) :
    ranges s ref = .ok rs ↔ RangeBytes s ref rs := by
  simp only [ranges, RangeBytes, bind_ok, Prod.exists, lookup_iff, readSpans_iff]
  constructor
  · rintro ⟨d, bd, xs, rest, enc, ok⟩
    split at ok
    · cases ok; exact ⟨(validRanges_iff ..).mp (by assumption), d, rest, bd, enc⟩
    · cases ok
  · rintro ⟨valid, d, rest, bd, enc⟩
    exact ⟨d, bd, rs, rest, enc, by simp [(validRanges_iff ..).mpr valid, pure, Except.pure]⟩

theorem locations_iff (s : Input) (ref : ListRef) (ls : Location.Pieces.Locals) :
    locations s ref = .ok ls ↔ LocationBytes s ref ls := by
  simp only [locations, LocationBytes, bind_ok, Prod.exists, lookup_iff,
    Location.ByteLists.readList_iff, Location.ByteLists.rows_iff, pure, Except.pure, Except.ok.injEq]
  constructor
  · rintro ⟨d, bd, raw, rest, enc, bs, rows, rfl⟩
    exact ⟨rfl, d, raw, rest, bd, enc, rows, rfl⟩
  · rintro ⟨ctx, d, raw, rest, bd, enc, rows, fb⟩
    exact ⟨d, bd, raw, rest, enc, ls.entries, rows, by rw [← ctx, ← fb]⟩

theorem link_iff (claims : Claims) (p : Linked) :
    claims.link = .ok p ↔ p.From claims := by
  cases p
  simp only [Claims.link, Linked.From, bind_ok, ranges_iff, locations_iff, pure, Except.pure,
    Except.ok.injEq, Linked.mk.injEq]
  grind

theorem check_sound (p : Linked) (actual : List Span) (frames : Locations) (m : Machine)
    (base fuel : Nat) (e : Expected) (ok : p.check actual frames m base fuel e = .ok true) :
    p.TrueAt actual frames m base fuel e := by
  unfold Linked.check at ok
  split at ok
  · have scope := (sameScope_iff ..).mp (by assumption)
    have state := Location.Pieces.checkAtPC_sound _ _ _ _ _ _ _ ok
    exact ⟨scope, (scope m.pc).mpr state.2.2.1, state⟩
  · cases ok

theorem decodeRanges_of_bytes {s : Input} {ref : ListRef} {rs : List Span}
    (h : RangeBytes s ref rs) : decodeRanges s.ctx s.src ref s.initial = .ok rs := by
  obtain ⟨valid, _, _, boundary, list⟩ := h
  simp [decodeRanges, start_spec boundary.1, (readSpans_iff ..).mpr list,
    (validRanges_iff ..).mpr valid, bind, Except.bind, pure, Except.pure]

end Silmaril.Proofs.Dwarf.Location.RangeLists
