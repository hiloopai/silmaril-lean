module

public import Silmaril.Prelude.Pages.Read.Thms
import Silmaril.Prelude.Bytes.Thms
import Silmaril.Proofs.Prelude.Pages.Read.RoundTrip

/-! # What full pages retain

For dense byte sources the only hidden bytes at a positive width are a short
terminal fragment. Without density a hole can hide unrelated bytes anywhere
in the same page. The finite snapshot criterion also covers sparse sources.
-/

public section
namespace Silmaril.PageRead

universe u v
variable {α : Type u} {β : Type v} [ByteSource α] [ByteSource β]

theorem HasCount.unique {r : PageRead} {m n : Nat} (h : HasCount r m) (k : HasCount r n) :
    m = n :=
  Proofs.Prelude.Pages.Read.RoundTrip.count_unique h k

theorem equivalent_dense_iff [Extent α] [Extent β] {a : α} {b : β}
    (ha : Dense a) (hb : Dense b) {size : Nat} (hs : 0 < size) :
    Equivalent size a b ↔
      Extent.length a / size = Extent.length b / size ∧
      ∀ i < Extent.length a / size * size, ByteSource.byte? a i = ByteSource.byte? b i :=
  Proofs.Prelude.Pages.Read.RoundTrip.equivalent_dense_iff ha hb hs

theorem equivalent_aligned_iff [Extent α] [Extent β] {a : α} {b : β}
    (ha : Dense a) (hb : Dense b) {size : Nat} (hs : 0 < size)
    (ax : size ∣ Extent.length a) (bx : size ∣ Extent.length b) :
    Equivalent size a b ↔ ByteSource.byte? a = ByteSource.byte? b :=
  Proofs.Prelude.Pages.Read.RoundTrip.equivalent_aligned_iff ha hb hs ax bx

theorem equivalent_snapshot_iff (src : α) (bs : List UInt8) :
    (∀ size, Equivalent size src bs) ↔
      readExact? src 0 bs.length = some bs ∧
      ∀ i, bs.length ≤ i → ByteSource.byte? src i = none :=
  Proofs.Prelude.Pages.Read.RoundTrip.equivalent_snapshot_iff src bs

/-- Equality of complete aligned page observations determines the byte list. -/
theorem equivalent_list_iff {a b : List UInt8} {size : Nat} (hs : 0 < size)
    (ha : size ∣ a.length) (hb : size ∣ b.length) : Equivalent size a b ↔ a = b := by
  rw [equivalent_aligned_iff (dense_list a) (dense_list b) hs ha hb]
  exact ⟨fun h => List.ext_getElem? (congrFun h), fun h => h ▸ rfl⟩

/-- Recover the existing KBytes equivalence, without recovering tree shape. -/
theorem equivalent_kbytes_iff {a b : KBytes} (ha : a.wf = true) (hb : b.wf = true)
    {size : Nat} (hs : 0 < size) (ax : size ∣ a.len) (bx : size ∣ b.len) :
    Equivalent size a b ↔ KBytes.Equiv a b := by
  simp only [← KBytes.length_toList a ha, ← KBytes.length_toList b hb] at ax bx
  exact ⟨fun h => (equivalent_list_iff hs ax bx).mp
    ((kbytes_equivalent a ha).symm.trans (h.trans (kbytes_equivalent b hb))),
    kbytes_equivalent_of_equiv ha hb⟩

theorem equivalent_leaf (size : Nat) (bs : List UInt8) :
    Equivalent size (.leaf bs.length (KBytes.leVal bs) : KBytes) bs := by
  have e := kbytes_equivalent (size := size) (.leaf bs.length (KBytes.leVal bs)) rfl
  simpa only [KBytes.toList, KBytes.unpack_leVal] using e

end Silmaril.PageRead
