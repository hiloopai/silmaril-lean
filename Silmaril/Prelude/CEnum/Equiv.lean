module

public import Silmaril.Prelude.CEnum.Thms
public import Mathlib.Logic.Equiv.Defs

/-! Optional Mathlib equivalences. The executable interfaces are independent of Mathlib. -/

@[expose] public section
namespace Silmaril

universe u

def CEnum.ordinalEquiv (T : Type u) [CEnum T] [Ordinal T] : Tag T ≃ Fin (Ordinal.count T) where
  toFun := Ordinal.index
  invFun := Ordinal.tagAt
  left_inv := Ordinal.tagAt_index
  right_inv := Ordinal.index_tagAt

namespace CEnum

variable (S T : Type) [CEnum S] [Ordinal S] [IntegerCode (Code S)] [Finite S]
  [CEnum T] [Ordinal T] [IntegerCode (Code T)] [Finite T]

def finiteEquiv : S ≃ Fin (Ordinal.count S) :=
  ⟨variant, fromIndex S, fromIndex_variant, variant_fromIndex⟩

/-- Equality of the canonical code sets induces a code-preserving equivalence. -/
def codeEquiv (same : sortedCodes S = sortedCodes T) : S ≃ T :=
  ⟨rename same, rename same.symm, rename_back same, rename_back same.symm⟩

theorem sortedCodes_eq_iff_equiv :
    sortedCodes S = sortedCodes T ↔ ∃ e : S ≃ T, ∀ x, intCode (e x) = intCode x :=
  ⟨fun h => ⟨codeEquiv S T h, intCode_rename h⟩, fun ⟨e, h⟩ =>
    sortedCodes_eq_of_maps e e.symm h fun y => by rw [← h, e.apply_symm_apply]⟩

end CEnum

def CEnum.storedEquiv (T : Type) [CEnum T] [Ordinal T] [CLayout.HasType T]
    [CLayout.HasType (Code T)] [Stored T] : T ≃ Fin (Ordinal.count T) where
  toFun := variant
  invFun := valueAt T
  left_inv := valueAt_variant
  right_inv := variant_valueAt

def CEnum.armEquiv (T : Type u) [CEnum T] : T ≃ Σ t : Tag T, Arm T t where
  toFun := split
  invFun p := p.2.val
  left_inv _ := rfl
  right_inv := by rintro ⟨_, x, rfl⟩; rfl

def CEnum.tagEquiv (T : Type u) [CEnum T] : Tag T ≃ Closed T where
  toFun := toClosed
  invFun := ofClosed
  left_inv := ofClosed_toClosed
  right_inv := toClosed_ofClosed

def CEnum.openEquiv (T : Type u) [CEnum T] : Open T ≃ Code T where
  toFun := Open.raw
  invFun := Open.mk
  left_inv _ := rfl
  right_inv _ := rfl

def CFlags.Set.wordEquiv (T : Type u) [CEnum T] [CFlags T] : Set T ≃ CEnum.Code T where
  toFun := toInt
  invFun := ofInt
  left_inv := ofInt_toInt
  right_inv := toInt_ofInt

end Silmaril
