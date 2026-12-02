module

public import Silmaril.Machine.Page.Packed.Defs
public import Silmaril.Machine.Page.Thms
public import Silmaril.Prelude.PackedNat.Log.Thms
public import Silmaril.Prelude.PackedNat.Bytes.Thms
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

end Silmaril.Machine.Page
