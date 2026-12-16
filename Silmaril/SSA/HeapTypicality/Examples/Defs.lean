module

public import Silmaril.SSA.HeapTypicality.Blocks.Defs

/-! Real instruction sequences in Neel Krishnaswami's standard SSA signature. -/

@[expose] public section

namespace SSA.HeapTypicality.Examples

open SSA.Std

/-- Return unit and retain all allocated cells. No fresh name occurs in the return value. -/
def allocate {Γ : Ctx sig} : ℕ → Reg sig Γ (.arr .unit)
  | 0 => .app .stoup .unit
  | k + 1 => .op .alloc (.pop (S := sig) (.num 0) .unit) (allocate k)

/-- The update stores exactly the value just read. -/
def putBack {Γ : Ctx sig} (l : Tm sig .pure Γ (.base .loc)) : Reg sig Γ (.arr .unit) :=
  .op .read l (.op .write (.pair (l.ren Ren.wk) (.var .z)) (.app .stoup .unit))

end SSA.HeapTypicality.Examples
