module

public import Silmaril.Prelude.Pages.Read.Defs

public section
namespace Silmaril.Proofs.Prelude.Pages.Read

open Silmaril.PageRead
universe u
variable {α : Type u} [ByteSource α]

theorem readExact?_eq_some_iff (src : α) (off n : Nat) (bs : List UInt8) :
    readExact? src off n = some bs ↔
      bs.length = n ∧ ∀ i < n, ByteSource.byte? src (off + i) = bs[i]? := by
  induction n generalizing off bs with
  | zero => simp [readExact?, eq_comm]
  | succ n ih =>
    unfold readExact?
    rw [List.range'_succ, List.mapM_cons]
    change ((ByteSource.byte? src off).bind fun b =>
      (readExact? src (off + 1) n).bind fun rest => some (b :: rest)) = some bs ↔ _
    simp only [Option.bind_eq_some_iff, Option.some.injEq, ih]
    constructor
    · rintro ⟨b, hb, rest, ⟨hl, hr⟩, rfl⟩
      refine ⟨by simp [hl], fun i hi => ?_⟩
      cases i with
      | zero => simpa using hb
      | succ j => simpa [Nat.add_assoc, Nat.add_comm 1] using hr j (by omega)
    · rintro ⟨hl, h⟩
      cases bs with
      | nil => simp at hl
      | cons b rest =>
        refine ⟨b, by simpa using h 0 (by omega), rest, ⟨by simpa using hl, ?_⟩, rfl⟩
        intro j hj
        simpa [Nat.add_assoc, Nat.add_comm 1] using h (j + 1) (by omega)

theorem readExact?_isSome_iff (src : α) (off n : Nat) :
    (readExact? src off n).isSome ↔ ∀ i < n, (ByteSource.byte? src (off + i)).isSome := by
  rw [Option.isSome_iff_exists]
  simp only [readExact?_eq_some_iff]
  constructor
  · rintro ⟨bs, hl, h⟩ i hi
    rw [h i hi, List.getElem?_eq_getElem (by omega)]
    rfl
  · intro h
    refine ⟨(List.range n).map (fun i => (ByteSource.byte? src (off + i)).getD 0),
      by simp, fun i hi => ?_⟩
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h i hi)
    simp [hi, hb]

theorem ofReader_eq_some_iff (size : Nat) (byte? : Nat → Option UInt8)
    (number : Nat) (bs : List UInt8) :
    ofReader size byte? number = some bs ↔
      0 < size ∧ 0 < number ∧ bs.length = size ∧
        ∀ i < size, byte? ((number - 1) * size + i) = bs[i]? := by
  unfold ofReader
  split
  · rename_i h
    rcases h with rfl | rfl <;> simp
  · rename_i h
    simp only [show 0 < size by omega, show 0 < number by omega, true_and]
    exact readExact?_eq_some_iff byte? _ _ _

theorem consistent_of_success {size : Nat} {r : PageRead}
    (h : ∀ p bs, r p = some bs → 0 < size ∧ 0 < p ∧ bs.length = size) :
    Consistent size r := by
  let byte? (a : Nat) := (r (a / size + 1)).bind fun bs => bs[a % size]?
  refine ⟨byte?, fun p bs hr => ?_⟩
  obtain ⟨hs, hp, hl⟩ := h p bs hr
  apply (ofReader_eq_some_iff ..).mpr
  refine ⟨hs, hp, hl, fun i hi => ?_⟩
  have page : ((p - 1) * size + i) / size + 1 = p := by
    rw [Nat.mul_comm (p - 1), Nat.mul_add_div hs, Nat.div_eq_of_lt hi, Nat.add_zero]
    omega
  simp only [byte?, page, hr, Option.bind_some, Nat.mul_add_mod_of_lt hi]

theorem dense_hasCount [Extent α] {src : α} (h : Dense src) {size : Nat} (hs : 0 < size) :
    HasCount (Source.pages size src) (Extent.length src / size) := by
  intro number
  change (ofReader size (ByteSource.byte? src) number).isSome ↔ _
  cases number with
  | zero => simp [ofReader]
  | succ k =>
    simp only [ofReader, Nat.ne_of_gt hs, Nat.succ_ne_zero, or_self, ↓reduceIte,
      Nat.add_sub_cancel, Nat.zero_lt_succ, true_and, Nat.le_div_iff_mul_le hs, Nat.succ_mul]
    change (readExact? src (k * size) size).isSome ↔ _
    rw [readExact?_isSome_iff]
    constructor
    · intro hall
      have := (h _).mp (hall (size - 1) (by omega))
      omega
    · intro bound i hi
      exact (h _).mpr (by omega)

theorem ofReader_one_iff {f g : Nat → Option UInt8} :
    PageRead.Equiv (ofReader 1 f) (ofReader 1 g) ↔ f = g := by
  constructor
  · intro h
    funext i
    apply Option.ext
    intro b
    have e : ofReader 1 f (i + 1) = some [b] ↔ ofReader 1 g (i + 1) = some [b] :=
      by rw [h]
    simpa [ofReader_eq_some_iff] using e
  · rintro rfl i
    rfl

end Silmaril.Proofs.Prelude.Pages.Read
