module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeLowerAt.Thms

@[expose] public section

/-! # Kernel-checked representative for the `STree` driver

`stDrv` has an `if` as another `if`'s condition, an `if` inside a block inside a branch, and a
rotation. `lowerModule_sTree` applies to it, with the fuel bound decided in the kernel. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.STreeLowerAtTests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

/-- `if (if x_0 => i32 { x_1 } else { x_0 }) => i32 { do i32 { if x_1 => … } } else
{ x_0.rotl(x_1) }`. -/
def stDrv : STree :=
  .ite (.ite (.local 0) (.local 1) (.local 0))
    (.blk (.ite (.local 1) (.local 0) (.local 1)))
    (.bin .rotl (.local 0) (.local 1))

example : stDrv.elabDepth = 5 ∧ stDrv.depth = 3 := by decide

/-- Production lowering on every located parse of the representative's shell. -/
theorem lowerModule_stDrv (p : Module Loc) (hp : SameUpToLoc p (boundModuleAst .i32 [stDrv.wax])) :
    Lower.lowerModule p = .ok (oneFuncLowered .i32 (stTcode stDrv)) :=
  lowerModule_sTree stDrv (by decide) p hp

end Silmaril.Wasm.Wax.Full.Decompile.Param.STreeLowerAtTests
