module

public import Silmaril.Prelude.Stream.Finite.Defs
public import Mathlib.Logic.Equiv.Defs
import Silmaril.Proofs.Prelude.Stream.Finite.Basic

/-! # Finite bit stream laws and list equivalence -/

@[expose] public section

namespace Silmaril.Streams

namespace FiniteRaw

@[simp] theorem get?_of_lt (s : FiniteRaw) {i : Nat} (h : i < s.bitLength) :
    s.get? i = some (s.bits.get i) := ite_eq_left h

@[simp] theorem get?_of_ge (s : FiniteRaw) {i : Nat} (h : s.bitLength ≤ i) :
    s.get? i = none := ite_eq_right (Nat.not_lt_of_ge h)

@[simp] theorem length_toList (s : FiniteRaw) : s.toList.length = s.bitLength :=
  List.length_ofFn

theorem getElem_toList (s : FiniteRaw) (i : Nat) (h : i < s.toList.length) :
    s.toList[i] = s.bits.get i := List.getElem_ofFn h

/-- Two observations agree exactly when their EOF and all preceding bits agree. -/
theorem toList_eq_iff (s t : FiniteRaw) :
    s.toList = t.toList ↔
      s.bitLength = t.bitLength ∧ ∀ i, i < s.bitLength → s.bits.get i = t.bits.get i :=
  Proofs.Prelude.Stream.Finite.toList_eq_iff s t

end FiniteRaw

namespace FiniteValid

theorem isFinite (s : FiniteValid) : IsFinite s.bits := ⟨s.bitLength, s.zeroTail⟩

@[simp] theorem bitLength_ofList (xs : List Bool) : (ofList xs).bitLength = xs.length := rfl

@[simp] theorem length_toList (s : FiniteValid) : s.toList.length = s.bitLength :=
  s.toFiniteRaw.length_toList

@[simp] theorem toList_ofList (xs : List Bool) : (ofList xs).toList = xs :=
  Proofs.Prelude.Stream.Finite.toList_ofList xs

@[simp] theorem ofList_toList (s : FiniteValid) : ofList s.toList = s :=
  Proofs.Prelude.Stream.Finite.ofList_toList s

/-- On valid streams the declared prefix determines the entire stream. -/
theorem ext_prefix {s t : FiniteValid} (hlen : s.bitLength = t.bitLength)
    (hget : ∀ i, i < s.bitLength → s.bits.get i = t.bits.get i) : s = t :=
  Proofs.Prelude.Stream.Finite.valid_ext hlen hget

/-- The declared length and the canonical tail give a bijection with finite bit lists. -/
def listEquiv : FiniteValid ≃ List Bool where
  toFun := toList
  invFun := ofList
  left_inv := ofList_toList
  right_inv := toList_ofList

end FiniteValid

@[simp] theorem FiniteRaw.normalize_bitLength (s : FiniteRaw) :
    s.normalize.bitLength = s.bitLength := s.length_toList

@[simp] theorem FiniteRaw.toList_normalize (s : FiniteRaw) :
    s.normalize.toList = s.toList := FiniteValid.toList_ofList _

theorem isFinite_iff_exists_valid (bits : BitStream) :
    IsFinite bits ↔ ∃ s : FiniteValid, s.bits = bits :=
  ⟨fun ⟨n, h⟩ => ⟨⟨⟨bits, n⟩, h⟩, rfl⟩, fun ⟨s, h⟩ => h ▸ s.isFinite⟩

end Silmaril.Streams
