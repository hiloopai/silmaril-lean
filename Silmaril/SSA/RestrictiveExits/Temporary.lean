module

public import Silmaril.SSA.RestrictiveExits.Allocating
public import Silmaril.SSA.RestrictiveExits.Store

/-! A temporary allocation beside a cell containing a possibly dangling pointer. -/

@[expose] public section
noncomputable section
namespace Silmaril.SSA.RestrictiveExits.Temporary

open _root_.SSA _root_.SSA.Ref _root_.SSA.Std
open scoped ProdAlg

abbrev ctx : Ctx sig := [.base .loc, .base .loc]
abbrev key : Tm sig .pure ctx (.base .loc) := .var .z
abbrev ptr : Tm sig .pure ctx (.base .val) := Tm.pop (S := sig) .ptr (.var (.s .z))
abbrev zero : Tm sig .pure ctx (.base .val) := Tm.pop (S := sig) (.num 0) .unit

/-- A singleton at the first location storing the second as a value. -/
def formula : FmlIn (thr ℕ) ctx := (BodyIn.pt key ptr).fml 0

def keep : LTyR (thr ℕ).parts ctx Cell.ret := .arr _ formula.assn.wk .one

/-- Allocate a cell, free it, then enter a local continuation block. -/
def before : Reg sig ctx Cell.ret := .op .alloc zero (.op .free (.var .z) Cell.block)

/-- Inline the continuation and simplify its projection. -/
def after : Reg sig ctx Cell.ret := .op .alloc zero (.op .free (.var .z) Cell.jump)

/-- The heap described by the formula when the key is 0 and the pointer is 1. -/
def pointer : Heap ℕ := Heap.single 0 (.name 1)

end Silmaril.SSA.RestrictiveExits.Temporary
