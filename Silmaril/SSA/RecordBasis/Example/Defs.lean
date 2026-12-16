module

public import Silmaril.SSA.RecordBasis.Thms

/-! A nonempty example in Krishnaswami’s standard model. -/

@[expose] public noncomputable section

namespace SSA.RecordBasis.Example

open Ref SSA.Std

abbrev Loc : sig.Ty := .base .loc

/-- An arbitrary address is the argument. Own one cell, at any
address, with the given number as its contents. -/
def cell (n : ℕ) : Assn (model ℕ) [Loc] where
  sat _ := {w | ∃ a : ℕ, w = Heap.single a (.num n)}
  smul_mem π _ _ h := by
    obtain ⟨a, rfl⟩ := h
    exact ⟨π a, Heap.smul_single π a (.num n)⟩

end SSA.RecordBasis.Example
