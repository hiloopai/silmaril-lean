module

public import Silmaril.Dwarf.Info.Packed.Defs
import Silmaril.Dwarf.Info.Payload.Thms
import Silmaril.Dwarf.Wire.Thms
import Silmaril.Proofs.Dwarf.Info.Packed.Bytes
import Silmaril.Proofs.Dwarf.Info.Packed.Fields
import Silmaril.Proofs.Dwarf.Info.Packed.Header
import Silmaril.Proofs.Dwarf.Info.Packed.Payload

public section
namespace Silmaril.Proofs.Dwarf.Info.Packed

open Silmaril.Dwarf Silmaril.Dwarf.Info Silmaril.Dwarf.Info.Packed
open Framing (Mark State Active Session)
variable {v : View} {c : Wire.Cursor} {a : Active} {m : Machine} {st next : State} {mark : Mark}

theorem to_ok {α : Type} {r : Except Error α} {x : α} (ok : r.toOption = some x) : r = .ok x := by
  cases r <;> cases ok; rfl

private theorem event (hd : v.Agrees c.data) (hl : a.header.stop = c.limit)
    (ok : v.event c.pos a = some (mark, next)) :
    ∃ ev rest, Read.event .little a.header a.table.declarations none c = .ok (ev, rest) ∧
      Framing.transition a ev = .ok (mark, next) := by
  unfold View.event at ok
  obtain ⟨⟨code, i⟩, run, tail⟩ := Option.bind_eq_some_iff.mp ok
  rw [hl] at run
  obtain ⟨mid, num, d, l, rfl⟩ := uleb hd run
  have read : Read.field Wire.uleb c = .ok (code, mid) := by
    simp [Read.field, (Wire.uleb_iff ..).mpr num, Except.mapError]
  dsimp only at tail
  split at tail
  · subst code
    refine ⟨.close c.pos mid.pos, mid, ?_, to_ok tail⟩
    unfold Read.event
    exact bind_ok (x := c) (mid := c) rfl (bind_ok read rfl)
  · rename_i nz
    obtain ⟨decl, found, tail⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨j, scan, result⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨r, xs, bytes, rfl⟩ := attributes (d ▸ hd) (hl.trans l.symm) scan
    let ev : Event := .entry ⟨c.pos, r.pos, none, code, decl.tag, decl.children, xs⟩
    refine ⟨ev, r, ?_, to_ok result⟩
    unfold Read.event
    refine bind_ok (x := c) (mid := c) rfl (bind_ok read ?_)
    simp only [beq_iff_eq, nz, ↓reduceIte, found]
    exact bind_ok (Payload.attributes_iff.mpr bytes) rfl

private theorem read (ok : m.read st = some (mark, next)) :
    m.session.read st = .ok (mark, next) := by
  let s := m.session
  have hd : m.info.Agrees s.data := image _
  change s.read st = _
  cases st with | mk pos a =>
  cases a with
  | none =>
    obtain ⟨h, hh, tail⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨t, found, eq⟩ := Option.bind_eq_some_iff.mp tail
    cases eq
    obtain ⟨id, allowed, raw, enc, lt⟩ := checked hd hh
    have lo : pos ≤ s.data.size := by
      have := enc.2.2.1
      unfold Header.first at lt
      simp only [id] at lt
      omega
    let c : Wire.Cursor := ⟨s.data, pos, s.data.size, lo, Nat.le_refl _⟩
    have cur : s.cursor pos s.data.size = .ok c := by simp [Session.cursor, lo, c]
    obtain ⟨body, rest, first, len, hdr, endPos⟩ :=
      replay (c := c) allowed raw enc (by rw [id]) rfl
    rw [id] at hdr
    change Read.header s.endian _ ⟨s.objectId, s.space, pos⟩ body = _ at hdr
    change Read.field (Wire.contribution s.endian) c = _ at len
    change h.Encoded s.endian s.data at enc
    change s.tables.find? _ = _ at found
    simp [Session.read, bind, Except.bind, cur, len, hdr, enc, lt, endPos, found]
    rfl
  | some a =>
    simp only [Machine.read] at ok
    split at ok
    · rename_i lim
      rw [← hd.1] at lim
      let c : Wire.Cursor := ⟨s.data, pos, a.header.stop, lim⟩
      have cur : s.cursor pos a.header.stop = .ok c := by simp [Session.cursor, lim, c]
      obtain ⟨ev, rest, run, trans⟩ := event (c := c) hd rfl ok
      change Read.event s.endian _ _ _ c = _ at run
      simp [Session.read, bind, Except.bind, cur, run, trans]
    · contradiction

theorem step (ok : m.step st = some (mark, next)) : m.session.step st = .ok (mark, next) := by
  obtain ⟨⟨x, y⟩, run, eq⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at eq
  split at eq
  · rename_i valid
    cases eq
    have lim : m.session.data.size = m.info.size := (image _).1
    simp [Session.step, read run, lim, valid]
  · contradiction

end Silmaril.Proofs.Dwarf.Info.Packed
