module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.Subtype.Defs

public section

/-! # Type equivalence and subtyping: basic properties -/

namespace Silmaril.Wasm.Wax.Full.Validate.TypeEnv

open Target

variable {E : TypeEnv}

/-- Equivalent types are subtypes of each other. -/
theorem defSub_of_eqv {x y : Nat} (h : E.eqv x y = true) : E.defSub x y = true := by
  simp [defSub, defSubN, h]

/-- Abstract heap-type matching is reflexive. -/
theorem absSub_refl (h : HeapType Nat) (hd : ∀ x, h ≠ .type x ∧ h ≠ .exact x) :
    absSub h h = true := by
  cases h <;> simp_all [absSub]

end Silmaril.Wasm.Wax.Full.Validate.TypeEnv
