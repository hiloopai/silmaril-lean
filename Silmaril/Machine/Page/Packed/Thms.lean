module

public import Silmaril.Machine.Page.Packed.Defs
public import Silmaril.Machine.Page.Thms
public import Silmaril.Prelude.PackedNat.Log.Thms
public import Silmaril.Prelude.PackedNat.Bytes.Thms
public import Silmaril.Prelude.PackedNat.Named.Thms
import Silmaril.Proofs.Machine.Page.Packed

/-! # Compressed pages as packed numbers: theorems

Every law compares pages by their bytes (`Page.read i` for `i < 2 ^ h`), because one byte string
can have several `Page` trees. Proofs are in `Silmaril.Proofs.Machine.Page.Packed`.

* **Bytes.** `getByte_toPacked` (both directions of byte equivalence follow:
  `toPacked_eq_toPacked_iff`), `read_ofPacked` and `getElem?_toListLE_toPacked`.
* **Round trips.** `toPacked_ofPacked` is an equation on packed values. `read_ofPacked_toPacked`
  is byte equality on pages.
* **Operations.**
  - `toPacked_update` (update is `setByte`);
  - `toPacked_compose`, `toPacked_left` and `toPacked_right` (the left half is the low half);
  - `toPacked_zero`, `ofPacked_zero`;
  - `toPacked_xor`.
-/

set_option linter.dupNamespace false
set_option exponentiation.threshold 32768

@[expose] public section

namespace Silmaril.Machine.Page

/-- Byte `i` of the packed page is byte `i` of the page. -/
theorem Page.getByte_toPacked {h : Nat} (p : Page h) {i : Nat} (hi : i < 2 ^ h) :
    p.toPacked.getByte i = p.read i :=
  Proofs.Machine.Page.Packed.getByte_toPacked p hi

theorem Page.read_ofPacked (h : Nat) (x : PackedLog h) {i : Nat} (hi : i < 2 ^ h) :
    (Page.ofPacked h x).read i = x.getByte i :=
  Proofs.Machine.Page.Packed.read_ofPacked h x hi

@[simp] theorem Page.toPacked_ofPacked (h : Nat) (x : PackedLog h) :
    (Page.ofPacked h x).toPacked = x :=
  Proofs.Machine.Page.Packed.toPacked_ofPacked h x

/-- The page rebuilt from its packed value has the same bytes (the tree may differ). -/
theorem Page.read_ofPacked_toPacked {h : Nat} (p : Page h) {i : Nat} (hi : i < 2 ^ h) :
    (Page.ofPacked h p.toPacked).read i = p.read i := by
  rw [Page.read_ofPacked h _ hi, Page.getByte_toPacked p hi]

/-- Two pages have the same packed value exactly when they have the same bytes. -/
theorem Page.toPacked_eq_toPacked_iff {h : Nat} (p q : Page h) :
    p.toPacked = q.toPacked ↔ ∀ i, i < 2 ^ h → p.read i = q.read i :=
  Proofs.Machine.Page.Packed.toPacked_eq_toPacked_iff p q

theorem Page.getElem?_toListLE_toPacked {h : Nat} (p : Page h) {i : Nat} (hi : i < 2 ^ h) :
    p.toPacked.toListLE[i]? = some (p.read i) :=
  Proofs.Machine.Page.Packed.getElem?_toListLE_toPacked p hi

theorem Page.length_toListLE_toPacked {h : Nat} (p : Page h) :
    p.toPacked.toListLE.length = 2 ^ h := by
  rw [PackedNat.length_toListLE]; omega

/-- Updating byte `i` of the page is `setByte i` on the packed value. -/
theorem Page.toPacked_update {h : Nat} (p : Page h) {i : Nat} (hi : i < 2 ^ h) (v : UInt8) :
    (p.update i v).toPacked = p.toPacked.setByte ⟨i, by omega⟩ v :=
  Proofs.Machine.Page.Packed.toPacked_update p hi v

/-- Composing halves is `PackedLog.join`: the left half becomes the low bytes. -/
theorem Page.toPacked_compose {h : Nat} (l r : Page h) :
    (Page.compose l r).toPacked = PackedLog.join l.toPacked r.toPacked :=
  Proofs.Machine.Page.Packed.toPacked_compose l r

theorem Page.toPacked_left {h : Nat} (p : Page (h + 1)) :
    p.left.toPacked = PackedLog.low p.toPacked :=
  Proofs.Machine.Page.Packed.toPacked_left p

theorem Page.toPacked_right {h : Nat} (p : Page (h + 1)) :
    p.right.toPacked = PackedLog.high p.toPacked :=
  Proofs.Machine.Page.Packed.toPacked_right p

@[simp] theorem Page.toPacked_zero (h : Nat) : (Page.zero : Page h).toPacked = 0 :=
  Proofs.Machine.Page.Packed.toPacked_zero h

/-- The zero number gives the canonical zero page (one `uniform` node). -/
@[simp] theorem Page.ofPacked_zero (h : Nat) : Page.ofPacked h 0 = Page.zero :=
  Proofs.Machine.Page.Packed.ofPacked_zero h

theorem Page.toPacked_xor {h : Nat} (p q : Page h) :
    (Page.xor p q).toPacked = p.toPacked ^^^ q.toPacked :=
  Proofs.Machine.Page.Packed.toPacked_xor p q

/-! ## Named heights -/

example (p : Page512) : Packed4096 := p.toPacked
example (p : Page1K) : Packed8192 := p.toPacked
example (p : Page2K) : Packed16384 := p.toPacked
example (p : Page4K) : Packed32768 := p.toPacked
example (x : Packed32768) : Page4K := Page.ofPacked 12 x

/-! ## Byte encodings and zero padding -/

/-- The packed page's little-endian bytes are the page's bytes `read 0, …, read (2 ^ h - 1)`. -/
theorem Page.toListLE_toPacked {h : Nat} (p : Page h) :
    p.toPacked.toListLE = (List.range (2 ^ h)).map p.read :=
  Proofs.Machine.Page.Packed.toListLE_toPacked p

/-- A page built from a byte list of at most `2 ^ h` bytes reads the list, zero-padded at the high
end. -/
theorem Page.read_ofPacked_of_ofListLE? {h : Nat} {bs : List UInt8} {x : PackedLog h}
    (hx : PackedNat.ofListLE? bs = some x) {i : Nat} (hi : i < 2 ^ h) :
    (Page.ofPacked h x).read i = bs[i]?.getD 0 :=
  Proofs.Machine.Page.Packed.read_ofPacked_of_ofListLE? hx hi

/-! ## Named heights

At the four named page sizes, a page's packed value has the named type, and the page's left and
right halves (`left`, `right`, `compose`) are the named low and high halves. These are byte-level
diagrams: `toPacked` forgets the tree shape, and `Page.ofPacked` gives back a page with the same
bytes (`Page.read_ofPacked_toPacked`), not necessarily the same tree. -/

/-- `Page512` (height 9): composing halves is `Packed4096.ofHalves`, left half low. -/
theorem Page512.toPacked_compose (l r : Page 8) :
    ((Page.compose l r : Page512).toPacked : Packed4096) =
      Packed4096.ofHalves l.toPacked r.toPacked := by
  rw [Page.toPacked_compose]; rfl

theorem Page512.toPacked_left (p : Page512) :
    (p.left.toPacked : Packed2048) = Packed4096.lowHalf p.toPacked := by
  rw [Page.toPacked_left]; exact PackedLog.low_eq_lowHalf_4096 _

theorem Page512.toPacked_right (p : Page512) :
    (p.right.toPacked : Packed2048) = Packed4096.highHalf p.toPacked := by
  rw [Page.toPacked_right]; exact PackedLog.high_eq_highHalf_4096 _

/-- Named → page → named is the identity. -/
theorem Page512.toPacked_ofPacked (x : Packed4096) : (Page.ofPacked 9 x).toPacked = x :=
  Page.toPacked_ofPacked 9 x

/-- Page → named → page keeps every byte. -/
theorem Page512.read_ofPacked_toPacked (p : Page512) {i : Nat} (hi : i < 512) :
    (Page.ofPacked 9 p.toPacked).read i = p.read i :=
  Page.read_ofPacked_toPacked p hi

/-- `Page1K` (height 10): composing halves is `Packed8192.ofHalves`, left half low. -/
theorem Page1K.toPacked_compose (l r : Page 9) :
    ((Page.compose l r : Page1K).toPacked : Packed8192) =
      Packed8192.ofHalves l.toPacked r.toPacked := by
  rw [Page.toPacked_compose]; rfl

theorem Page1K.toPacked_left (p : Page1K) :
    (p.left.toPacked : Packed4096) = Packed8192.lowHalf p.toPacked := by
  rw [Page.toPacked_left]; exact PackedLog.low_eq_lowHalf_8192 _

theorem Page1K.toPacked_right (p : Page1K) :
    (p.right.toPacked : Packed4096) = Packed8192.highHalf p.toPacked := by
  rw [Page.toPacked_right]; exact PackedLog.high_eq_highHalf_8192 _

/-- Named → page → named is the identity. -/
theorem Page1K.toPacked_ofPacked (x : Packed8192) : (Page.ofPacked 10 x).toPacked = x :=
  Page.toPacked_ofPacked 10 x

/-- Page → named → page keeps every byte. -/
theorem Page1K.read_ofPacked_toPacked (p : Page1K) {i : Nat} (hi : i < 1024) :
    (Page.ofPacked 10 p.toPacked).read i = p.read i :=
  Page.read_ofPacked_toPacked p hi

/-- `Page2K` (height 11): composing halves is `Packed16384.ofHalves`, left half low. -/
theorem Page2K.toPacked_compose (l r : Page 10) :
    ((Page.compose l r : Page2K).toPacked : Packed16384) =
      Packed16384.ofHalves l.toPacked r.toPacked := by
  rw [Page.toPacked_compose]; rfl

theorem Page2K.toPacked_left (p : Page2K) :
    (p.left.toPacked : Packed8192) = Packed16384.lowHalf p.toPacked := by
  rw [Page.toPacked_left]; exact PackedLog.low_eq_lowHalf_16384 _

theorem Page2K.toPacked_right (p : Page2K) :
    (p.right.toPacked : Packed8192) = Packed16384.highHalf p.toPacked := by
  rw [Page.toPacked_right]; exact PackedLog.high_eq_highHalf_16384 _

/-- Named → page → named is the identity. -/
theorem Page2K.toPacked_ofPacked (x : Packed16384) : (Page.ofPacked 11 x).toPacked = x :=
  Page.toPacked_ofPacked 11 x

/-- Page → named → page keeps every byte. -/
theorem Page2K.read_ofPacked_toPacked (p : Page2K) {i : Nat} (hi : i < 2048) :
    (Page.ofPacked 11 p.toPacked).read i = p.read i :=
  Page.read_ofPacked_toPacked p hi

/-- `Page4K` (height 12): composing halves is `Packed32768.ofHalves`, left half low. -/
theorem Page4K.toPacked_compose (l r : Page 11) :
    ((Page.compose l r : Page4K).toPacked : Packed32768) =
      Packed32768.ofHalves l.toPacked r.toPacked := by
  rw [Page.toPacked_compose]; rfl

theorem Page4K.toPacked_left (p : Page4K) :
    (p.left.toPacked : Packed16384) = Packed32768.lowHalf p.toPacked := by
  rw [Page.toPacked_left]; exact PackedLog.low_eq_lowHalf_32768 _

theorem Page4K.toPacked_right (p : Page4K) :
    (p.right.toPacked : Packed16384) = Packed32768.highHalf p.toPacked := by
  rw [Page.toPacked_right]; exact PackedLog.high_eq_highHalf_32768 _

/-- Named → page → named is the identity. -/
theorem Page4K.toPacked_ofPacked (x : Packed32768) : (Page.ofPacked 12 x).toPacked = x :=
  Page.toPacked_ofPacked 12 x

/-- Page → named → page keeps every byte. -/
theorem Page4K.read_ofPacked_toPacked (p : Page4K) {i : Nat} (hi : i < 4096) :
    (Page.ofPacked 12 p.toPacked).read i = p.read i :=
  Page.read_ofPacked_toPacked p hi

end Silmaril.Machine.Page
