module

public import Silmaril.Machine.CBackend.Lir.Bag.Defs

/-! Contract transfer from an installed canonical Lir entry. -/

@[expose] public section
namespace Silmaril.Machine.Lir.Bag

variable {Method R Hook Target : Type} [DecidableEq R]

/-- The scoped target execution supplies progress. The ambient execution
supplies the returns checked by callers. The observation relation can include
ABI restoration, ordered call receipts, result bytes, and a memory frame. -/
structure ReturnValidation (bag : Lir.Bag Method R) (link : Installation R)
    (watch : FuncId → Option Hook) (start : State R) (scopedRun ambient : Target → Prop)
    (resultRel : List (Receipt Hook) → List Word → Memory → Target → Prop) : Prop where
  progress : ∀ calls values mem, bag.Run link watch start calls values mem → ∃ result, scopedRun result
  returns : ∀ result, ambient result → ∃ calls values mem,
    bag.Run link watch start calls values mem ∧ resultRel calls values mem result

end Silmaril.Machine.Lir.Bag
