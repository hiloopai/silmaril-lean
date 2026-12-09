module

public import Silmaril.Prelude.Stream.Finite.Defs

public section

namespace Silmaril.Proofs.Prelude.Stream.Finite

open Silmaril.Streams

theorem toList_eq_iff (s t : FiniteRaw) :
    s.toList = t.toList ↔
      s.bitLength = t.bitLength ∧ ∀ i, i < s.bitLength → s.bits.get i = t.bits.get i := by
  constructor
  · intro h
    have hlen : s.bitLength = t.bitLength := by simpa [FiniteRaw.toList] using congrArg List.length h
    refine ⟨hlen, fun i hi => ?_⟩
    have ht : i < t.bitLength := hlen ▸ hi
    have hget := congrArg (fun xs : List Bool => xs[i]?) h
    simpa [FiniteRaw.toList, hi, ht] using hget
  · rintro ⟨hlen, hget⟩
    apply List.ext_getElem
    · simpa [FiniteRaw.toList] using hlen
    · intro i hi ht
      simpa [FiniteRaw.toList] using hget i (by simpa [FiniteRaw.toList] using hi)

theorem toList_ofList (xs : List Bool) : (FiniteValid.ofList xs).toList = xs := by
  apply List.ext_getElem
  · simp [FiniteValid.ofList, FiniteValid.toList, FiniteRaw.toList]
  · intro i hi hx
    simp [FiniteValid.ofList, FiniteValid.toList, FiniteRaw.toList, List.getD_eq_getElem?_getD]

theorem valid_ext {s t : FiniteValid} (hlen : s.bitLength = t.bitLength)
    (hget : ∀ i, i < s.bitLength → s.bits.get i = t.bits.get i) : s = t := by
  have hbits : s.bits = t.bits := by
    apply BitStream.ext
    funext i
    by_cases hi : i < s.bitLength
    · exact hget i hi
    · exact (s.zeroTail i (Nat.le_of_not_gt hi)).trans
        (t.zeroTail i (hlen ▸ Nat.le_of_not_gt hi)).symm
  cases s with
  | mk s _ =>
    cases t with
    | mk t _ =>
      cases s
      cases t
      cases hlen
      cases hbits
      rfl

theorem ofList_toList (s : FiniteValid) : FiniteValid.ofList s.toList = s := by
  have h := (toList_eq_iff (FiniteValid.ofList s.toList).toFiniteRaw s.toFiniteRaw).mp
    (toList_ofList s.toList)
  exact valid_ext h.1 h.2

end Silmaril.Proofs.Prelude.Stream.Finite
