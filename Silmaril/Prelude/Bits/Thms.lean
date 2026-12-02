module

public import Silmaril.Prelude.Bits.Defs
public import Silmaril.Prelude.Bits.Packed.Thms
import Silmaril.Proofs.Prelude.Bits.Basic

/-! # Kernel bits: the operations against `toList`

Every operation of `Silmaril.KBits` is specified by `toList : KBits → List Bit`. The
hypotheses are `t.wf = true` (cached lengths are correct) and that the requested bits are in
range. Proofs are in `Silmaril.Proofs.Prelude.Bits.Basic`.
-/

@[expose] public section

namespace Silmaril.KBits

open Packed

theorem length_toList (t : KBits) (ht : t.wf = true) : t.toList.length = t.len :=
  Proofs.Prelude.Bits.length_toList t ht

/-- The list view of one canonical leaf is the list it was built from. -/
theorem toList_ofList (bs : List Bit) : (ofList bs).toList = bs :=
  Proofs.Prelude.Bits.toList_kofList bs

theorem toList_append (a b : KBits) : (a ++ b).toList = a.toList ++ b.toList := rfl

/-! ## Windows at arbitrary bit offsets -/

/-- `read` is the canonical packed value of the requested bits (zero padding). -/
theorem read_repr (t : KBits) (off w : Nat) (ht : t.wf = true) (h : off + w ≤ t.len) :
    Repr w (fun i => t.toList.getD (off + i) false) (t.read off w) :=
  Proofs.Prelude.Bits.read_repr t off w ht h

/-- The bits of a read are the bits requested. -/
theorem toList_read (t : KBits) (off w : Nat) (ht : t.wf = true) (h : off + w ≤ t.len) :
    Packed.toList w (t.read off w) = (t.toList.drop off).take w :=
  Proofs.Prelude.Bits.toList_read t off w ht h

theorem len_slice (t : KBits) (off w : Nat) : (t.slice off w).len = w :=
  Proofs.Prelude.Bits.len_slice t off w

theorem wf_slice (t : KBits) (off w : Nat) (ht : t.wf = true) (h : off + w ≤ t.len) :
    (t.slice off w).wf = true :=
  (Proofs.Prelude.Bits.slice_spec t off w ht h).1

theorem toList_slice (t : KBits) (off w : Nat) (ht : t.wf = true) (h : off + w ≤ t.len) :
    (t.slice off w).toList = (t.toList.drop off).take w :=
  (Proofs.Prelude.Bits.slice_spec t off w ht h).2

/-! ## Canonical equality -/

/-- Two well-formed trees hold the same bits iff they have the same length and the same
canonical packed value: the kernel decides bit-list equality by one `Nat` comparison. -/
theorem toList_eq_iff_read_eq {a b : KBits} (ha : a.wf = true) (hb : b.wf = true) :
    a.toList = b.toList ↔ a.len = b.len ∧ a.read 0 a.len = b.read 0 b.len :=
  Proofs.Prelude.Bits.toList_eq_iff_read_eq ha hb

/-! ## Kernel bytes -/

/-- A `KBytes` leaf of `n` bytes, unchanged, is a packed leaf of `8 * n` bits. -/
theorem packed_toList_unpack (n v : Nat) :
    Packed.toList (8 * n) v = (KBytes.unpack n v).flatMap octetBits :=
  Proofs.Prelude.Bits.packed_toList_unpack n v

theorem len_ofKBytes (t : KBytes) : (ofKBytes t).len = 8 * t.len :=
  Proofs.Prelude.Bits.len_ofKBytes t

theorem wf_ofKBytes (t : KBytes) : (ofKBytes t).wf = t.wf :=
  Proofs.Prelude.Bits.wf_ofKBytes t

/-- Flattening: the bits of kernel bytes, most significant bit of each byte first. -/
theorem toList_ofKBytes (t : KBytes) : (ofKBytes t).toList = t.toList.flatMap octetBits :=
  Proofs.Prelude.Bits.toList_ofKBytes t

/-- A window as kernel bytes: the requested bits, then `8 * octets w - w` zero bits. -/
theorem bytes_window (t : KBits) (off w : Nat) (ht : t.wf = true) (h : off + w ≤ t.len) :
    (t.window off w).bytes.toList.flatMap octetBits =
      (t.toList.drop off).take w ++ List.replicate (8 * octets w - w) false :=
  Proofs.Prelude.Bits.bytes_window t off w ht h

theorem bitLen_window (t : KBits) (off w : Nat) : (t.window off w).bitLen = w := rfl

/-- Windows are valid padded bytes (`octets w` bytes, zero padding). -/
theorem window_valid (t : KBits) (off w : Nat) (ht : t.wf = true) (h : off + w ≤ t.len) :
    (t.window off w).valid = true :=
  Proofs.Prelude.Bits.window_valid t off w ht h

/-- The bits of padded bytes are the first `bitLen` bits of the bytes. -/
theorem toList_padded_toKBits (p : Padded) (hp : p.bytes.wf = true)
    (hl : p.bitLen ≤ 8 * p.bytes.len) :
    p.toKBits.toList = (p.bytes.toList.flatMap octetBits).take p.bitLen :=
  Proofs.Prelude.Bits.toList_padded_toKBits p hp hl

/-- A window read back as bits is the window: the padding is dropped again. -/
theorem toList_window_toKBits (t : KBits) (off w : Nat) (ht : t.wf = true)
    (h : off + w ≤ t.len) :
    (t.window off w).toKBits.toList = (t.toList.drop off).take w :=
  Proofs.Prelude.Bits.window_toKBits t off w ht h

/-! ## Checked aligned bytes -/

/-- `toKBytes?` answers exactly when the length is a whole number of bytes. -/
theorem toKBytes?_isSome (t : KBits) : (t.toKBytes?).isSome = decide (t.len % 8 = 0) :=
  Proofs.Prelude.Bits.toKBytes?_isSome t

/-- The bytes of an aligned tree hold its bits. -/
theorem toKBytes?_spec (t : KBits) (ht : t.wf = true) {b : KBytes} (h : t.toKBytes? = some b) :
    b.wf = true ∧ 8 * b.len = t.len ∧ b.toList.flatMap octetBits = t.toList :=
  Proofs.Prelude.Bits.toKBytes?_spec t ht h

/-- Structural inverse: bytes flattened to bits come back as the same tree (every leaf of
`ofKBytes b` is byte aligned, so `toKBytes?` relabels it). -/
theorem toKBytes?_ofKBytes (b : KBytes) : (ofKBytes b).toKBytes? = some b :=
  Proofs.Prelude.Bits.toKBytes?_ofKBytes b

end Silmaril.KBits
