module

public import Silmaril.Prelude.CEnum.Reflection.Defs
public import Silmaril.Prelude.CEnum.Finite.Thms

/-! # Ordinals, stored codes and the partial inverse -/

public section
namespace Silmaril.CEnum

variable {S : Type} [CEnum S] [Ordinal S] [CLayout.HasType S]
  [CLayout.HasType (Code S)] [Stored S]

@[simp] theorem valueAt_variant (x : S) : valueAt S (variant x) = x := by
  simp only [valueAt, variant, Ordinal.tagAt_index, Stored.restore_project]

@[simp] theorem variant_valueAt (i : Fin (Ordinal.count S)) : variant (valueAt S i) = i := by
  simp only [variant, valueAt, Stored.project_restore, Ordinal.index_tagAt]

/-- Inverses of the same projection agree, independently of how they were supplied. -/
theorem fromIndex_eq_valueAt [IntegerCode (Code S)] [Finite S] (i : Fin (Ordinal.count S)) :
    fromIndex S i = valueAt S i := by
  rw [← valueAt_variant (fromIndex S i), variant_fromIndex]

end Silmaril.CEnum
