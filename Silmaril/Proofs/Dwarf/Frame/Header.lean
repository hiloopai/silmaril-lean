module

public import Silmaril.Dwarf.Frame.Encoding.Defs
import Silmaril.Dwarf.Wire.Thms
import Silmaril.Proofs.Dwarf.Frame.Grammar

public section
namespace Silmaril.Proofs.Dwarf.Frame.Header

open Silmaril.Dwarf Silmaril.Dwarf.Frame Silmaril.Dwarf.Frame.Encoding
open Wire (Endian Cursor Field)

private theorem zero {α : Type} (e : Endian) (c : Cursor)
    (k : Cursor → Except DecodeError α) (err : DecodeError) (x : α) :
    (Grammar.field DecodeError.wire (Wire.uint e 1)
      (fun n mid => if n = 0 then k mid else .error err) c) = .ok x ↔
      ∃ mid, Field e 1 c 0 mid ∧ k mid = .ok x := by
  rw [Grammar.field_ok]
  constructor
  · rintro ⟨n, mid, h, hk⟩
    split at hk
    · subst n; exact ⟨mid, (Wire.uint_iff ..).mp h, hk⟩
    · contradiction
  · rintro ⟨mid, h, hk⟩
    exact ⟨0, mid, (Wire.uint_iff ..).mpr h, hk⟩

private theorem address (e : Endian) (start : Nat) (c : Cursor) (w : Width) (rest : Cursor) :
    Decode.addressLayout e start none c = .ok (w, rest) ↔
      ∃ mid, Field e 1 c w.bytes mid ∧ Field e 1 mid 0 rest := by
  unfold Decode.addressLayout
  rw [Grammar.field_ok]
  constructor
  · rintro ⟨n, mid, hn, h⟩
    split at h
    all_goals try contradiction
    all_goals
      obtain ⟨_, hs, he⟩ := (zero ..).mp h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj he)
      exact ⟨mid, (Wire.uint_iff ..).mp hn, hs⟩
  · rintro ⟨mid, hn, hs⟩
    refine ⟨w.bytes, mid, (Wire.uint_iff ..).mpr hn, ?_⟩
    cases w <;> exact (zero ..).mpr ⟨rest, hs, rfl⟩

private theorem layout (e : Endian) (start v : Nat) (legacy : Option Width) (a : Cursor)
    (w : Width) (c : Cursor) :
    Decode.headerLayout e start v legacy a = .ok (w, c) ↔
      ∃ b, Field e 1 a 0 b ∧ Sizes e legacy v b w c := by
  unfold Decode.headerLayout
  split
  · simp [Sizes, zero, address]
  · simp only [zero]; simp [Sizes, Decode.addressLayout, eq_comm]
  · simp only [zero]; simp [Sizes, Decode.addressLayout, eq_comm]
  · simp [Sizes]; grind

private theorem bind_pair {α β : Type} (x : Except DecodeError (α × Cursor))
    (f : α × Cursor → Except DecodeError β) (b : β) :
    (x >>= f) = .ok b ↔ ∃ v c, x = .ok (v, c) ∧ f (v, c) = .ok b := by
  cases x with
  | error err => simp [bind, Except.bind]
  | ok pair => obtain ⟨a, c⟩ := pair; simp [bind, Except.bind, and_assoc]

private theorem aligned {α : Type} (i : Decode.Entry) (w : Width)
    (f : Unit → Except DecodeError α) (a : α) :
    (Decode.aligned i w >>= f) = .ok a ↔
      i.start % w.bytes = 0 ∧ i.body.limit % w.bytes = 0 ∧ f () = .ok a := by
  unfold Decode.aligned
  split <;> simp_all [bind, Except.bind]

private theorem read {α : Type} (r : Wire.Reader α) (c : Cursor) (x : α) (rest : Cursor) :
    Decode.read r c = .ok (x, rest) ↔ r c = .ok (x, rest) := by
  unfold Decode.read
  cases r c <;> simp [Except.mapError]

private theorem returnField (e : Endian) (v : Nat) (t : Cursor) (ret : Nat) (rest : Cursor) :
    (if v = 1 then Wire.uint e 1 else Wire.uleb) t = .ok (ret, rest) ↔
      (if v = 1 then Field e 1 t ret rest else Unsigned t ret rest) := by
  split <;> simp [Wire.uint_iff, Wire.uleb_iff, Unsigned]

theorem header_iff (e : Endian) (legacy : Option Width) (item : Decode.Entry)
    (w : Width) (code : Nat) (data : Int) (ret : Nat) (rest : Cursor) :
    Decode.commonHeader e legacy item = .ok ((w, code, data, ret), rest) ↔
      Encoding.Header e legacy item w code data ret rest := by
  simp only [Decode.commonHeader, bind_pair, read, aligned, layout, Wire.uint_iff,
    returnField, Wire.uleb_iff, Wire.sleb_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨v, a, hv, _, c, ⟨b, hb, hs⟩, lo, hi, _, d, hc, _, t, hd, _, _, hr,
      ⟨rfl, rfl, rfl, rfl⟩, rfl⟩
    exact ⟨lo, hi, v, a, b, c, d, t, hv, hb, hs, hc, hd, hr⟩
  · rintro ⟨lo, hi, v, a, b, c, d, t, hv, hb, hs, hc, hd, hr⟩
    exact ⟨v, a, hv, w, c, ⟨b, hb, hs⟩, lo, hi, code, d, hc, data, t, hd, ret, rest, hr,
      ⟨rfl, rfl, rfl, rfl⟩, rfl⟩

end Silmaril.Proofs.Dwarf.Frame.Header
