module

public import Silmaril.Dwarf.Location.GnuClient.Defs
import Silmaril.Dwarf.Info.GnuViews.Thms
import Silmaril.Dwarf.Location.GnuViews.Thms
import Silmaril.Dwarf.Location.RangeLists.Thms
import Silmaril.Proofs.Dwarf.Location.Pieces.Values
import Silmaril.Proofs.Dwarf.Location.Pieces.Model

public section

namespace Silmaril.Proofs.Dwarf.Location.GnuClient

open Silmaril.Dwarf Silmaril.Dwarf.Location.GnuClient
open Silmaril.Dwarf.Location (Context Size)
open Pieces (bind_ok map_ok)

theorem claims_iff {u : Info.DebugUnit} {r : Claim} : r ∈ claims u ↔ Declared u r := by
  rw [claims, List.mem_mergeSort, List.mem_filterMap]
  constructor
  · rintro ⟨d, hd, read⟩
    unfold claim at read
    cases att : d.attribute 0x2137 with
    | none => simp [att] at read
    | some a =>
      cases pair : Info.GnuViews.project u.header d a with
      | none => simp [att, pair] at read
      | some p =>
        cases p with
        | inlineEntry => simp [att, pair] at read
        | locations v l =>
          simp [att, pair] at read
          subst r
          have ok := Info.GnuViews.project_iff.mp pair
          have eq := ok.2.2.2.2.2.2.1
          rw [eq] at att ok
          exact ⟨hd, att, ok⟩
  · rintro ⟨mem, att, ok⟩
    refine ⟨r.die, mem, ?_⟩
    simp [claim, att, Info.GnuViews.project_iff.mpr ok]
    rfl

theorem walk_iff (ctx : Context) (low : Nat) (c : Wire.Cursor) (rs : List Claim)
    (bs : List Binding) :
    walk ctx low c rs = .ok bs ↔ Layout ctx low c bs ∧ bs.map Binding.owner = rs := by
  constructor
  · induction rs generalizing c bs with
    | nil =>
      simp only [walk]
      split
      · intro h; cases h; exact ⟨.done (by assumption), rfl⟩
      · intro h; cases h
    | cons r rs ih =>
      simp only [walk]
      split
      · intro h; cases h
      simp only [bind_ok, map_ok, Prod.exists, Location.GnuViews.packet_iff,
        pure, Except.pure, Except.ok.injEq]
      rintro ⟨ls, next, pkt, tail, rest, rfl⟩
      obtain ⟨layout, owners⟩ := ih _ _ rest
      exact ⟨.packet (by grind) pkt layout, by simp [owners]⟩
  · rintro ⟨layout, rfl⟩
    induction layout with
    | done eq => simp [walk, eq]
    | packet start body _ ih =>
      simp [walk, start, (Location.GnuViews.packet_iff ..).mpr body, Except.mapError,
        bind, Except.bind, ih]
      rfl

theorem complete {src : Info.Sections} {obj : Nat} {idx : Index}
    (h : decode src obj = .ok idx) : Complete src obj idx := by
  unfold decode at h
  simp only [bind_ok, map_ok] at h
  obtain ⟨⟨ts, us⟩, raw, h⟩ := h
  cases us with
  | nil => cases h
  | cons u rest =>
    cases rest with
    | cons => cases h
    | nil =>
      dsimp only at h
      split at h
      next data present =>
        split at h
        next name form low pc =>
          generalize (if u.header.addressSize = 4 then Size.word else Size.double) = size at h
          split at h
          next supported =>
            simp only [bind_ok, map_ok, Prod.exists, Location.RangeLists.header_iff] at h
            obtain ⟨t, next, hdr, h⟩ := h
            split at h
            · cases h
            simp only [bind_ok, walk_iff, pure, Except.pure, Except.ok.injEq] at h
            obtain ⟨bs, ⟨layout, owners⟩, rfl⟩ := h
            refine ⟨ts, data, _, low, t, next, (Info.GnuViews.complete raw).1,
              (Info.GnuViews.decode_iff.mp raw).2, present, supported, hdr,
              by grind, by grind, by grind, layout, ?_⟩
            intro r
            rw [owners, claims_iff]
          next => cases h
        next => cases h
      next => cases h

end Silmaril.Proofs.Dwarf.Location.GnuClient
