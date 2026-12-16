module

public import Silmaril.Dwarf.Info.Packed.Header
import Silmaril.Dwarf.Wire.Thms
import Silmaril.Proofs.Dwarf.Info.Packed.Bytes
import Silmaril.Proofs.Dwarf.Info.Packed.Fields

public section
namespace Silmaril.Proofs.Dwarf.Info.Packed

open Silmaril.Dwarf Silmaril.Dwarf.Info Silmaril.Dwarf.Info.Packed
open Wire (Cursor Endian)
variable {h : Header} {e : Endian} {c : Cursor}

private def fields (e : Endian) (h : Header) :=
  Wire.encode e 2 (if h.version == .v4 then 4 else 5) ++
    commonBytes e h ++ extraBytes e h.format.offsetSize h.kind

private theorem parts (h : Header) (e : Endian) :
    h.image e = Wire.lengthBytes e h.format h.unitLength ++ fields e h := by
  cases ver : h.version <;> cases fmt : h.format <;>
    simp [Header.image, Wire.lengthBytes, fields, commonBytes, extraBytes, ver, fmt, List.append_assoc]
  all_goals cases h.kind <;> rfl

private theorem first (h : Header) (e : Endian) :
    h.id.start + h.format.lengthSize + (fields e h).length = h.first := by
  cases ver : h.version <;> cases k : h.kind <;>
    simp [fields, commonBytes, extraBytes, Header.first, ver, k, Wire.encode_length] <;> omega

private theorem parse (a : h.allowed) (raw : rawKind h) (rep : h.representable)
    (limit : c.limit = h.stop) (pos : c.pos = h.id.start + h.format.lengthSize)
    {tail : List UInt8} (bytes : c.bytes = fields e h ++ tail) :
    ∃ r, Read.header e h.format h.id c = .ok (h, r) ∧ r.pos = h.first := by
  have len := congrArg List.length bytes
  simp only [Wire.bytes_length, List.length_append, Cursor.remaining] at len
  simp only [fields, List.append_assoc] at bytes
  obtain ⟨i, x, li, xs⟩ := version h.version c _ bytes
  obtain ⟨j, y, lj, ys⟩ := common a raw rep i _ xs
  obtain ⟨r, z, lr, zs⟩ := extra rep j _ ys
  have bound := lr.trans (lj.trans (li.trans limit))
  have endPos := congrArg List.length zs
  simp only [Wire.bytes_length, Cursor.remaining] at endPos
  have := first h e
  have := c.bounded.1
  have := r.bounded.1
  refine ⟨r, ?_, by omega⟩
  unfold Read.header
  refine bind_ok x (bind_ok y (bind_ok z (bind_ok (x := r) (mid := r) rfl ?_)))
  simp only [bound, a, ↓reduceIte]
  rfl

private theorem suffix (enc : h.Encoded e c.data) (pos : c.pos = h.id.start)
    (lim : c.limit = c.data.size) : ∃ tail, c.bytes = h.image e ++ tail := by
  have hi := c.bounded.1
  rw [Wire.bytes_slice, ← enc.2.2.2, ByteArray.data_extract, Array.toList_extract,
    List.extract_eq_take_drop, ← pos]
  have eq : c.remaining = (c.data.data.toList.drop c.pos).length := by
    simp only [Cursor.remaining, lim, Array.length_toList, List.length_drop]; rfl
  rw [eq, List.take_length]
  exact ⟨_, (List.take_append_drop ..).symm⟩

/-- Reverse the checked header image at its original section position. -/
theorem replay (a : h.allowed) (raw : rawKind h) (enc : h.Encoded e c.data)
    (pos : c.pos = h.id.start) (lim : c.limit = c.data.size) :
    ∃ body rest r, Read.field (Wire.contribution e) c = .ok ((h.format, body), rest) ∧
      Read.header e h.format h.id body = .ok (h, r) ∧ r.pos = h.first := by
  obtain ⟨tail, bytes⟩ := suffix enc pos lim
  rw [parts, List.append_assoc] at bytes
  have n := enc.1
  simp only [Header.representable, Bool.and_eq_true, decide_eq_true_eq] at n
  have bound : h.unitLength < h.format.lengthBound := by
    have := n.1.2
    cases f : h.format <;> simpa [f, Wire.Format.lengthBound, Wire.Format.offsetSize] using this
  obtain ⟨start, length, adv, bs⟩ := Wire.length_roundtrip _ _ _ _ _ bound bytes
  have len := congrArg List.length bs
  simp only [Wire.bytes_length, List.length_append, Cursor.remaining] at len
  have eq := first h e
  obtain ⟨_, le, hi, _⟩ := enc
  obtain ⟨_, limit, beginPos⟩ := adv
  let k := h.stop - h.first
  have tailLen : k ≤ tail.length := by unfold k; omega
  let bodyBytes := fields e h ++ tail.take k
  have total : bodyBytes.length = h.unitLength := by
    simp only [bodyBytes, Header.unitLength, List.length_append, List.length_take, Nat.min_eq_left tailLen]
    unfold k; omega
  have split : start.bytes = bodyBytes ++ tail.drop k := by simp [bodyBytes, bs]
  obtain ⟨body, rest, part, whole, _⟩ := Wire.take_prefix _ _ _ split
  rw [total] at part
  have p := part.2.1
  have l := part.2.2.1
  have hp : body.pos = h.id.start + h.format.lengthSize := by omega
  have hl : body.limit = h.stop := by unfold Header.unitLength at l; omega
  obtain ⟨r, read, firstPos⟩ := parse a raw (by assumption) hl hp whole
  refine ⟨body, rest, r, ?_, read, firstPos⟩
  simp [Read.field, Wire.contribution, length, (Wire.take_iff ..).mpr part, Except.mapError]

theorem checked {v : View} {data : ByteArray} {id : UnitId} (hd : v.Agrees data)
    (ok : v.header id = some h) :
    h.id = id ∧ h.allowed ∧ rawKind h ∧ h.Encoded .little data ∧ h.first < h.stop := by
  simp only [View.header] at ok
  split at ok
  · rename_i valid
    have he := Option.some.inj ok
    have eq : h.id = id := by rw [← he]; rfl
    rw [he] at valid
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at valid
    obtain ⟨⟨⟨⟨⟨a, raw⟩, rep⟩, lt⟩, lim⟩, bytes⟩ := valid
    have := first h .little
    have := hd.1
    rw [← eq] at bytes
    have len : h.id.start + (h.first - h.id.start) = h.first := by omega
    have img := slice hd (pos := h.id.start) (n := h.first - h.id.start) (by omega)
    rw [len] at img
    exact ⟨eq, a, raw, ⟨rep, by omega, by omega, img.trans bytes⟩, lt⟩
  · contradiction

end Silmaril.Proofs.Dwarf.Info.Packed
