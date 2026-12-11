module

public import Silmaril.Machine.Memory.PageRead.Thms
public import Silmaril.Machine.Memory.Thms
public import Silmaril.Prelude.Pages.Read.RoundTrip.Thms
import Silmaril.Prelude.Bytes.Thms

/-! # Recovering deterministic memory from page observations -/

public section
namespace Silmaril.Machine.Memory

open Silmaril.PageRead

theorem equivalent_one_iff (a b : Memory) : Equivalent 1 a b ↔ a = b :=
  ⟨fun h => ext_readByte? (congrFun (ofReader_one_iff.mp h.equiv)),
    fun h => h ▸ ⟨fun _ => rfl⟩⟩

theorem eq_ofReader_iff {α : Type} [ByteSource α] (m : Memory) (src : α) :
    m = Memory.ofReader (ByteSource.byte? src) ↔ ∀ size, Equivalent size m src :=
  ⟨fun h size => h ▸ equivalent_ofReader src size,
    fun h => (equivalent_one_iff ..).mp ((h 1).trans (equivalent_ofReader src 1).symm)⟩

/-- Reading the prefix alone cannot establish that there are no bytes after it. -/
theorem eq_listReader_iff (m : Memory) (bs : List UInt8) :
    m = Memory.ofReader (ByteSource.byte? bs) ↔
      m.readBytes? 0 bs.length = some bs ∧ ∀ i, bs.length ≤ i → m.readByte? i = none := by
  rw [eq_ofReader_iff, equivalent_snapshot_iff, readExact?_eq_readBytes?]
  rfl

/-- Tree shape and any high unused leaf digits are unobservable. -/
theorem eq_kbytesReader_iff (m : Memory) (xs : KBytes) (h : xs.wf = true) :
    m = Memory.ofReader xs.get? ↔
      m.readBytes? 0 xs.len = some xs.toList ∧ ∀ i, xs.len ≤ i → m.readByte? i = none := by
  rw [show xs.get? = ByteSource.byte? xs.toList from funext (KBytes.get?_eq xs h),
      eq_listReader_iff, KBytes.length_toList xs h]

/-- Explicit determinization reads only singleton cells. This also applies to
the points of `Memory.Nondet` and `Memory.Uninit`. No inverse is asserted. -/
theorem readExact?_determinize_iff (p : Cellwise.Point UInt8) (off : Nat) (bs : List UInt8) :
    readExact? (determinize p) off bs.length = some bs ↔
      ∀ i (hi : i < bs.length), p (off + i) = {bs[i]} := by
  rw [readExact?_eq_readBytes?, readBytes?_eq_some_iff]
  simp only [true_and]
  grind [determinize_apply_eq_some_iff]

end Silmaril.Machine.Memory
