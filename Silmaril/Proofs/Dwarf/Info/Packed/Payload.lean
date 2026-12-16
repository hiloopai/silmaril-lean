module

public import Silmaril.Dwarf.Info.Packed.Payload
import Silmaril.Proofs.Dwarf.Info.Packed.Bytes

public section
namespace Silmaril.Proofs.Dwarf.Info.Packed

open Silmaril.Dwarf Silmaril.Dwarf.Info Silmaril.Dwarf.Info.Packed
open Wire (Cursor)
variable {v : View} {c : Cursor} {pos lim n j : Nat} {h : Header}

private theorem advanced (ok : advance lim pos n = some j) : pos + n ≤ lim ∧ pos + n = j := by
  simpa [advance] using ok

private theorem lengthField {w : Option Nat} (hd : v.Agrees c.data)
    (ok : v.lengthField c.limit c.pos w = some (n, j)) :
    ∃ r, Payload.Length .little w c n r ∧ r.data = c.data ∧ r.limit = c.limit ∧ r.pos = j := by
  cases w with
  | none => exact uleb hd ok
  | some w =>
    obtain ⟨_, le, eq⟩ := Option.map_eq_some_iff.mp ok
    cases eq
    obtain ⟨lim, rfl⟩ := advanced le
    exact uint hd lim

theorem skip {l : Layout} (hd : v.Agrees c.data) (ok : v.skip c.limit c.pos l = some j) :
    ∃ r x, Payload.Encodes .little l c x r ∧ r.data = c.data ∧ r.limit = c.limit ∧ r.pos = j := by
  cases l with
  | fixed n =>
    obtain ⟨lim, rfl⟩ := advanced ok
    obtain ⟨r, bytes, tail⟩ := uint hd lim
    exact ⟨r, _, ⟨_, bytes, rfl⟩, tail⟩
  | address n =>
    simp only [View.skip] at ok
    split at ok
    · obtain ⟨lim, rfl⟩ := advanced ok
      obtain ⟨r, bytes, tail⟩ := uint hd lim
      exact ⟨r, _, ⟨_, ⟨by assumption, bytes⟩, rfl⟩, tail⟩
    · contradiction
  | unsignedLeb =>
    obtain ⟨⟨n, i⟩, run, rfl⟩ := Option.map_eq_some_iff.mp ok
    obtain ⟨r, bytes, tail⟩ := uleb hd run
    exact ⟨r, _, ⟨_, bytes, rfl⟩, tail⟩
  | signedLeb =>
    obtain ⟨r, _, bytes, tail⟩ := sleb hd ok
    exact ⟨r, _, ⟨_, bytes, rfl⟩, tail⟩
  | empty x =>
    cases ok
    exact ⟨c, x, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩
  | string =>
    have := c.bounded
    obtain ⟨bs, nz, atBytes, len, le⟩ := stringEnd hd (by omega) ok
    let r : Cursor := ⟨c.data, j, c.limit, by omega, c.bounded.2⟩
    exact ⟨r, _, ⟨bs, ⟨nz, atBytes, rfl, rfl, by dsimp [r]; omega⟩, rfl⟩, rfl, rfl, rfl⟩
  | block w =>
    obtain ⟨⟨n, i⟩, run, step⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨mid, len, d, l, p⟩ := lengthField hd run
    obtain ⟨le, eq⟩ := advanced step
    have lim := c.bounded.2
    let r : Cursor := ⟨c.data, j, c.limit, by omega, lim⟩
    let slice : Cursor := ⟨c.data, i, j, by omega, by omega⟩
    have part : Wire.Partition mid slice r n := by simp [Wire.Partition, Wire.Advanced, slice, r, d, l, p, eq]
    exact ⟨r, _, ⟨n, mid, slice, len, part, rfl⟩, rfl, rfl, rfl⟩

private theorem select {k f g : Nat} (hd : v.Agrees c.data)
    (ok : v.select c.limit k c.pos f = some (g, j)) :
    ∃ r, Payload.Selectors f c g r ∧ r.data = c.data ∧ r.limit = c.limit ∧ r.pos = j := by
  induction k generalizing f c with
  | zero =>
    rw [View.select] at ok
    split at ok
    · contradiction
    · cases ok; exact ⟨c, .done (by assumption), rfl, rfl, rfl⟩
  | succ k ih =>
    rw [View.select] at ok
    split at ok
    · subst f
      obtain ⟨⟨f, i⟩, run, tail⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨mid, num, d, l, rfl⟩ := uleb hd run
      rw [← l] at tail
      obtain ⟨r, chain, d', l', p⟩ := ih (d ▸ hd) tail
      exact ⟨r, .next num chain, d'.trans d, l'.trans l, p⟩
    · cases ok; exact ⟨c, .done (by assumption), rfl, rfl, rfl⟩

private theorem attr {s : Spec} (hd : v.Agrees c.data) (hl : h.stop = c.limit)
    (ok : v.attribute h c.pos s = some j) :
    ∃ r x, Payload.AttributeBytes .little h s c x r ∧ r.data = c.data ∧ r.limit = c.limit ∧ r.pos = j := by
  unfold View.attribute at ok
  rw [hl] at ok
  obtain ⟨⟨f, i⟩, run, tail⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨mid, chain, d, l, rfl⟩ := select hd run
  dsimp only at tail
  split at tail
  · contradiction
  · rename_i valid
    simp only [not_or, Decidable.not_not, Bool.not_eq_true] at valid
    obtain ⟨w, shape, last⟩ := Option.bind_eq_some_iff.mp tail
    rw [← l] at last
    obtain ⟨r, x, bytes, d', l', pos⟩ := skip (d ▸ hd) last
    exact ⟨r, ⟨s.name, f, x⟩, ⟨valid.1, rfl, valid.2, mid, w, chain, shape, bytes⟩,
      d'.trans d, l'.trans l, pos⟩

theorem attributes {ss : List Spec} (hd : v.Agrees c.data) (hl : h.stop = c.limit)
    (ok : v.attributes h c.pos ss = some j) :
    ∃ r xs, Payload.Attributes .little h ss c xs r ∧ r.pos = j := by
  induction ss generalizing c with
  | nil => cases ok; exact ⟨c, [], .nil, rfl⟩
  | cons s ss ih =>
    obtain ⟨_, head, tail⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨mid, x, a, d, l, rfl⟩ := attr hd hl head
    obtain ⟨r, xs, b, pos⟩ := ih (d ▸ hd) (hl.trans l.symm) tail
    exact ⟨r, x :: xs, .cons a b, pos⟩

end Silmaril.Proofs.Dwarf.Info.Packed
