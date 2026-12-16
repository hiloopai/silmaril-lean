module

public import Silmaril.Dwarf.Names.Aranges.Defs
import Silmaril.Dwarf.Names.Index.Thms

/-! # The executable grammar and the independent field and tuple relations -/

public section
namespace Silmaril.Proofs.Dwarf.Names.Aranges
open Silmaril.Dwarf.Wire Silmaril.Dwarf.Names.Aranges
open Silmaril.Dwarf.Names.Index (Rule Series framed_iff)

variable {e : Endian} {f : Format} {h : Header} {c d : Cursor} {x : Item}

private theorem header_iff :
    (header e f).encodes c h d ↔ h.format = f ∧ h.Fields e c d := by
  constructor
  · rintro ⟨ver, a, hv, rest⟩
    dsimp only at rest
    split at rest
    · cases rest
    · have : ver = 2 := by omega
      subst ver
      obtain ⟨u, b, hu, w, g, hw, s, z, hs, tail⟩ := rest
      dsimp only at tail
      split at tail
      · cases tail
      · obtain ⟨gap, last, hg, rfl, rfl⟩ := tail
        exact ⟨rfl, Nat.pos_of_ne_zero (by assumption), a, b, g, z, gap, hv, hu, hw, hs, hg⟩
  · rintro ⟨rfl, pos, a, b, g, z, gap, hv, hu, hw, hs, hg⟩
    refine ⟨2, a, hv, ?_⟩
    dsimp only
    rw [ite_eq_right (by decide : ¬(2 ≠ 2))]
    refine ⟨h.unit, b, hu, h.addressSize, g, hw, h.segmentSize, z, hs, ?_⟩
    dsimp only
    rw [ite_eq_right (by omega : h.addressSize ≠ 0)]
    exact ⟨gap, d, hg, rfl, rfl⟩

private theorem tuple_iff : (tuple e h).encodes c x d ↔ x.Fields e h c d := by
  constructor
  · rintro ⟨s, a, hs, v, b, hv, n, z, hn, rfl, rfl⟩
    exact ⟨a, b, hs, hv, hn⟩
  · rintro ⟨a, b, hs, hv, hn⟩
    exact ⟨x.segment, a, hs, x.start, b, hv, x.size, d, hn, rfl, rfl⟩

private theorem item_iff (out : Option Item) :
    (item e h).encodes c out d ↔
      match out with
      | none => terminal.Fields e h c d
      | some v => v.Fields e h c d ∧ v.Valid h := by
  constructor
  · rintro ⟨v, z, hv, tail⟩
    dsimp only at tail
    split at tail
    · obtain ⟨rfl, rfl⟩ := tail
      subst v
      exact tuple_iff.mp hv
    · split at tail
      · obtain ⟨rfl, rfl⟩ := tail
        exact ⟨tuple_iff.mp hv, by assumption⟩
      · cases tail
  · cases out with
    | none =>
      intro hv
      refine ⟨terminal, d, tuple_iff.mpr hv, ?_⟩
      dsimp only
      rw [ite_eq_left rfl]
      exact ⟨rfl, rfl⟩
    | some v =>
      rintro ⟨hv, valid⟩
      have ne : v ≠ terminal := by rintro rfl; exact Nat.lt_irrefl 0 valid.1
      refine ⟨v, d, tuple_iff.mpr hv, ?_⟩
      dsimp only
      rw [ite_eq_right ne, ite_eq_left valid]
      exact ⟨rfl, rfl⟩

theorem tuple_span (ok : x.Fields e h c d) : Advanced c d h.stride := by
  obtain ⟨a, b, ⟨_, ⟨_, _, _, ha⟩, _⟩, ⟨_, ⟨_, _, _, hb⟩, _⟩, ⟨_, ⟨_, _, _, hd⟩, _⟩⟩ := ok
  unfold Advanced Header.stride at *
  exact ⟨hd.1.trans (hb.1.trans ha.1), by omega, by omega⟩

private theorem series_iff {xs : List Item} (pos : 0 < h.addressSize) :
    Series (item e h).encodes c xs d ↔ Run e h c xs d := by
  constructor
  · intro ok
    induction ok with
    | stop hx => exact .stop ((item_iff none).mp hx)
    | next hx _ _ ih =>
      obtain ⟨fields, valid⟩ := (item_iff _).mp hx
      exact .next fields valid ih
  · intro ok
    induction ok with
    | stop hx => exact .stop ((item_iff none).mpr hx)
    | @next c mid z x xs fields valid _ ih =>
      obtain ⟨_, hl, hp⟩ := tuple_span fields
      have := mid.bounded.1
      unfold Header.stride at hp
      exact .next ((item_iff _).mpr ⟨fields, valid⟩) (by unfold Cursor.remaining; omega) ih

theorem read_iff (e : Endian) (c : Cursor) (t : Table) (d : Cursor) :
    (read e).run c = .ok (t, d) ↔ Encodes e c t d := by
  unfold Silmaril.Dwarf.Names.Aranges.read
  rw [framed_iff]
  constructor
  · rintro ⟨f, n, mid, payload, stop, len, part, ⟨h, first, hh, xs, last, hr, rfl, rfl⟩, done⟩
    obtain ⟨rfl, fields⟩ := header_iff.mp hh
    exact ⟨n, mid, payload, first, stop, len, part, fields, (series_iff fields.1).mp hr, done⟩
  · rintro ⟨n, mid, payload, first, stop, len, part, fields, hr, done⟩
    exact ⟨t.header.format, n, mid, payload, stop, len, part,
      ⟨t.header, first, header_iff.mpr ⟨rfl, fields⟩, t.items, stop,
        (series_iff fields.1).mpr hr, rfl, rfl⟩, done⟩

end Silmaril.Proofs.Dwarf.Names.Aranges
