module

public import Silmaril.Prelude.CEnum.Reflection.Defs

/-! # Ordinals, stored codes and the partial inverse -/

public section
namespace Silmaril.CEnum

universe u
variable {T : Type u} [CEnum T] [Ordinal T]

@[simp] theorem codeAt_variant (x : T) : codeAt T (variant x) = flatten x :=
  congrArg encode (Ordinal.tagAt_index _)

@[simp] theorem index?_codeAt (i : Fin (Ordinal.count T)) : index? T (codeAt T i) = some i := by
  simp only [index?, codeAt, decode_encode, Option.map_some, Ordinal.index_tagAt]

theorem codeAt_injective : Function.Injective (codeAt T) := by
  intro i j h
  simpa only [index?_codeAt, Option.some.injEq] using congrArg (index? T) h

theorem variant_eq_iff (x y : T) : variant x = variant y ↔ flatten x = flatten y := by
  rw [← codeAt_variant, ← codeAt_variant]
  exact ⟨congrArg (codeAt T), fun h => codeAt_injective h⟩

theorem index?_eq_some_iff (c : Code T) (i : Fin (Ordinal.count T)) :
    index? T c = some i ↔ codeAt T i = c := by
  refine ⟨fun h => ?_, fun h => h ▸ index?_codeAt i⟩
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
  exact (congrArg encode (Ordinal.tagAt_index t)).trans (encode_decode ht)

theorem index?_eq_none_iff (c : Code T) : index? T c = none ↔ ¬Valid T c := by
  unfold index? Valid
  cases decode c <;> simp

variable {S : Type} [CEnum S] [Ordinal S] [CLayout.HasType S]
  [CLayout.HasType (Code S)] [Stored S]

@[simp] theorem valueAt_variant (x : S) : valueAt S (variant x) = x := by
  simp only [valueAt, variant, Ordinal.tagAt_index, Stored.restore_project]

@[simp] theorem variant_valueAt (i : Fin (Ordinal.count S)) : variant (valueAt S i) = i := by
  simp only [variant, valueAt, Stored.project_restore, Ordinal.index_tagAt]

end Silmaril.CEnum
