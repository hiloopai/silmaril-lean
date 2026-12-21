module

public import Silmaril.Prelude.Erasure.Defs
public import Mathlib.Logic.Equiv.Defs

/-! # Logical equivalences induced by erasure -/

@[expose] public section

namespace Silmaril

universe u v

/-- Ordinary logical isomorphism, using the existing `Nonempty` typeclass.
It makes no representation claim and doesn't select a map. Use `Equiv.symm`
and `Equiv.trans` explicitly to reverse or compose witnesses. -/
abbrev Isomorphic (α : Sort u) (β : Sort v) : Prop := Nonempty (α ≃ β)

namespace Erasure

/-- The forward map is definitionally `eraseTo`. Only the inverse uses choice. -/
noncomputable def equiv (α : Sort u) (E : Sort v) [h : Erasure α E] : α ≃ E where
  toFun := h.eraseTo
  invFun := Classical.choose h.inverse_exists
  left_inv := (Classical.choose_spec h.inverse_exists).1
  right_inv := (Classical.choose_spec h.inverse_exists).2

variable {α : Sort u} {E : Sort v} [Erasure α E]

instance : Isomorphic α E := ⟨equiv α E⟩

@[simp] theorem symm_eraseTo (a : α) : (equiv α E).symm (eraseTo a) = a :=
  (equiv α E).symm_apply_apply a

@[simp] theorem eraseTo_symm (e : E) : eraseTo ((equiv α E).symm e) = e :=
  (equiv α E).apply_symm_apply e

end Erasure

/-- The preferred carrier is already erased, so a second search selects identity. -/
theorem erase_idem {α : Sort u} [PreferredErasure α] (a : α) :
    erase (erase a) = erase a := rfl

end Silmaril
