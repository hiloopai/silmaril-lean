module

public import Silmaril.Dwarf.Location.GnuViews.Defs
import Silmaril.Dwarf.Location.RangeLists.Thms
import Silmaril.Dwarf.Location.ByteLists.Thms
import Silmaril.Dwarf.Wire.Thms
import Silmaril.Proofs.Dwarf.Location.GnuViews.Pairs
import Silmaril.Proofs.Dwarf.Location.Pieces.Values
import Silmaril.Proofs.Dwarf.Location.Pieces.Model

public section

namespace Silmaril.Proofs.Dwarf.Location.GnuViews

open Silmaril.Dwarf Silmaril.Dwarf.Location Silmaril.Dwarf.Location.GnuViews
open Wire (Cursor)
open Pieces (bind_ok map_ok)

theorem packet_iff (ctx : Context) (initial : Option Nat) (c : Cursor) (pos : Nat)
    (ls : Locals) (rest : Cursor) :
    packet ctx initial c pos = .ok (ls, rest) ↔ Packet ctx initial c pos ls rest := by
  unfold packet Packet
  split
  · grind
  split
  · grind
  simp only [bind_ok, map_ok, Prod.exists, Wire.take_iff, Location.ByteLists.readList_iff,
    Location.ByteLists.rows_iff, readPairs_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨views, list, part, raw, endAt, enc, bs, rows, rs, binds, rfl, rfl⟩
    exact ⟨by grind, by omega, rfl, views, list, raw, bs, part, enc, rows, binds, rfl⟩
  · rintro ⟨_, _, eq, views, list, raw, bs, part, enc, rows, binds, fb⟩
    exact ⟨views, list, part, raw, rest, enc, bs, rows, ls.rows, binds, by rw [← eq, ← fb], rfl⟩

theorem packet_bounds {ctx : Context} {initial : Option Nat} {c rest : Cursor} {pos : Nat}
    {ls : Locals} (h : Packet ctx initial c pos ls rest) :
    c.pos < pos ∧ pos < rest.pos ∧ rest.data = c.data ∧ rest.limit = c.limit := by
  obtain ⟨_, lo, _, _, _, _, _, part, enc, _⟩ := h
  have progress := Location.ByteLists.encoded_moves _ _ _ _ _ enc
  obtain ⟨_, _, _, data, limit, split⟩ := part
  exact ⟨lo, by omega, progress.1.trans data, progress.2.1.trans limit⟩

private theorem advance_iff (ctx : Context) (initial : Option Nat) (c dst : Cursor)
    (ps : List Prior) : advance ctx initial c ps = .ok dst ↔ Prefix ctx initial c ps dst := by
  constructor
  · induction ps generalizing c with
    | nil => intro h; cases h; exact .nil _
    | cons p ps ih =>
      cases p <;>
        simp only [advance, bind_ok, map_ok, Prod.exists, Location.ByteLists.readList_iff, packet_iff]
      · rintro ⟨_, _, enc, tail⟩; exact .ordinary enc (ih _ tail)
      · rintro ⟨_, _, pair, tail⟩; exact .paired pair (ih _ tail)
  · intro h
    induction h with
    | nil => rfl
    | ordinary list _ ih =>
      simp [advance, (Location.ByteLists.readList_iff ..).mpr list, Except.mapError,
        bind, Except.bind, ih]
    | paired pair _ ih => simp [advance, (packet_iff ..).mpr pair, bind, Except.bind, ih]

theorem decode_iff (s : Input) (ls : Locals) (rest : Cursor) :
    decode s = .ok (ls, rest) ↔ Bound s ls rest := by
  unfold decode Bound
  split
  · constructor
    · intro h; cases h
    · grind
  simp only [bind_ok, map_ok, Prod.exists, Location.RangeLists.header_iff]
  constructor
  · rintro ⟨t, next, header, h⟩
    split at h
    · cases h
    split at h
    · cases h
    simp only [bind_ok, advance_iff] at h
    obtain ⟨start, prior, h⟩ := h
    split at h
    · cases h
    exact ⟨by grind, by grind, t, next, start, header, by grind, by omega, prior,
      by omega, (packet_iff ..).mp h⟩
  · rintro ⟨_, _, t, next, start, header, fmt, empty, prior, pos, pair⟩
    refine ⟨t, next, header, ?_⟩
    simp [fmt, empty, (advance_iff ..).mpr prior, pos, (packet_iff ..).mpr pair, bind, Except.bind]

theorem packet_rows {ctx : Context} {initial : Option Nat} {c rest : Cursor} {pos : Nat}
    {ls : Locals} (h : Packet ctx initial c pos ls rest) :
    ∃ views list raw, views.data = c.data ∧ views.pos = c.pos ∧ views.limit = pos ∧
      Location.RangeLists.At c pos list ∧ Location.ByteLists.Encoded .v5 ctx.size list raw rest ∧
      Location.ByteLists.Rows ctx initial raw.rows (ls.rows.map Row.block) ∧
      Binds views (ls.rows.map Row.block) ls.rows ∧ ls.fallback = raw.fallback := by
  have bounds := packet_bounds h
  obtain ⟨_, _, _, views, list, raw, bs, part, enc, rows, binds, fb⟩ := h
  rw [projection binds]
  obtain ⟨vd, vp, vl, ld, ll, lp⟩ := part
  have := rest.bounded
  exact ⟨views, list, raw, vd, vp, by omega, ⟨by omega, by omega, ld, ll, by omega⟩,
    enc, rows, binds, fb⟩

end Silmaril.Proofs.Dwarf.Location.GnuViews
