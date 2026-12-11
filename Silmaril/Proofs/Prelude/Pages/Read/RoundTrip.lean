module

public import Silmaril.Prelude.Pages.Read.Thms

public section
namespace Silmaril.Proofs.Prelude.Pages.Read.RoundTrip

open Silmaril.PageRead
universe u v
variable {α : Type u} {β : Type v} [ByteSource α] [ByteSource β]

theorem count_unique {r : PageRead} {m n : Nat} (h : HasCount r m) (k : HasCount r n) :
    m = n := by
  have hm := (h m).symm.trans (k m)
  have hn := (k n).symm.trans (h n)
  omega

theorem equivalent_dense_iff [Extent α] [Extent β] {a : α} {b : β}
    (ha : Dense a) (hb : Dense b) {size : Nat} (hs : 0 < size) :
    Equivalent size a b ↔
      Extent.length a / size = Extent.length b / size ∧
      ∀ i < Extent.length a / size * size, ByteSource.byte? a i = ByteSource.byte? b i := by
  have ca := dense_hasCount ha hs
  have cb := dense_hasCount hb hs
  constructor
  · intro h
    rw [← funext h.equiv] at cb
    refine ⟨count_unique ca cb, fun i hi => ?_⟩
    have hp := (Nat.div_lt_iff_lt_mul hs).mpr hi
    obtain ⟨bs, hx⟩ := Option.isSome_iff_exists.mp ((ca (i / size + 1)).mpr ⟨Nat.zero_lt_succ _, hp⟩)
    have hy := (h.equiv _).symm.trans hx
    have readA := ((ofReader_eq_some_iff _ _ _ _).mp hx).2.2.2
    have readB := ((ofReader_eq_some_iff _ _ _ _).mp hy).2.2.2
    have hj := Nat.mod_lt i hs
    have e := (readA _ hj).trans (readB _ hj).symm
    simpa only [Nat.add_sub_cancel, Nat.mul_comm (i / size), Nat.div_add_mod] using e
  · rintro ⟨hc, eq⟩
    refine ⟨fun p => ?_⟩
    rw [← hc] at cb
    by_cases hp : 0 < p ∧ p ≤ Extent.length a / size
    · obtain ⟨bs, hx⟩ := Option.isSome_iff_exists.mp ((ca p).mpr hp)
      rw [hx]
      symm
      obtain ⟨_, _, hl, hr⟩ := (ofReader_eq_some_iff _ _ _ _).mp hx
      apply (ofReader_eq_some_iff ..).mpr
      refine ⟨hs, hp.1, hl, fun i hi => ?_⟩
      have bound := Nat.mul_le_mul_right size hp.2
      have he : (p - 1) * size + size = p * size := by
        rw [← Nat.succ_mul, show (p - 1).succ = p by omega]
      exact (eq _ (by omega)).symm.trans (hr i hi)
    · have hna := mt (ca p).mp hp
      have hnb := mt (cb p).mp hp
      rw [Option.not_isSome_iff_eq_none.mp hna, Option.not_isSome_iff_eq_none.mp hnb]

theorem equivalent_aligned_iff [Extent α] [Extent β] {a : α} {b : β}
    (ha : Dense a) (hb : Dense b) {size : Nat} (hs : 0 < size)
    (ax : size ∣ Extent.length a) (bx : size ∣ Extent.length b) :
    Equivalent size a b ↔ ByteSource.byte? a = ByteSource.byte? b := by
  constructor
  · intro h
    obtain ⟨hc, eq⟩ := (equivalent_dense_iff ha hb hs).mp h
    rw [Nat.div_mul_cancel ax] at eq
    have hl : Extent.length a = Extent.length b := by
      rw [← Nat.div_mul_cancel ax, hc, Nat.div_mul_cancel bx]
    funext i
    by_cases hi : i < Extent.length a
    · exact eq i hi
    · have hna := mt (ha i).mp hi
      have hnb := mt (hb i).mp (hl ▸ hi)
      rw [Option.not_isSome_iff_eq_none.mp hna, Option.not_isSome_iff_eq_none.mp hnb]
  · intro e
    exact equivalent_of_byte_eq (congrFun e)

theorem equivalent_snapshot_iff (src : α) (bs : List UInt8) :
    (∀ size, Equivalent size src bs) ↔
      readExact? src 0 bs.length = some bs ∧
      ∀ i, bs.length ≤ i → ByteSource.byte? src i = none := by
  rw [equivalent_all_iff, readExact?_eq_some_iff]
  simp only [true_and, Nat.zero_add]
  constructor
  · intro h
    exact ⟨fun i _ => congrFun h i, fun i hi => (congrFun h i).trans (List.getElem?_eq_none hi)⟩
  · rintro ⟨within, outside⟩
    funext i
    by_cases hi : i < bs.length
    · exact within i hi
    · exact (outside i (by omega)).trans (List.getElem?_eq_none (by omega)).symm

end Silmaril.Proofs.Prelude.Pages.Read.RoundTrip
