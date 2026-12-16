module

public import Silmaril.SSA.ReturningRecords.Defs

/-! A two-block loop in Neel Krishnaswami's real λ_lab syntax. -/

@[expose] public section
namespace SSA.ReturningRecords.Example

open SSA.Std

abbrev Loc : sig.Ty := .base .loc
abbrev K : sig.LTy := .arr Loc

/-- Allocate a cell pointing to the argument and return its fresh address. -/
def direct {Γ : Ctx sig} : Lbl sig Γ K K :=
  .lam (.op (S := sig) .alloc (.pop (S := sig) .ptr (.var .z)) (.app .stoup (.var .z)))

/-- The first block allocates and jumps back into the second block.
The second block forwards the address through the outer exit. -/
def body {Γ : Ctx sig} : Lbl sig Γ (.prod K (.prod K K)) (.prod K K) :=
  .pair (.lam (.op (S := sig) .alloc (.pop (S := sig) .ptr (.var .z)) (.app (.snd (.snd .stoup)) (.var .z))))
    (.fst .stoup)

def loop {Γ : Ctx sig} : Lbl sig Γ K K := .fst (.fix .stoup body)

end SSA.ReturningRecords.Example
