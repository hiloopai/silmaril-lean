module

import Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeLowBridge.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeLowerBody.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.EBlock.Thms

/-! # `BTree` bridge: elaboration's output lowers to the tree's code

Representatives, with every tree premise discharged. The parameter names and locations are free,
and the lowering state is any state binding `x_0` and `x_1` to themselves.
* `bRight` (`x_0 - do i64 { x_1 * x_0; }`): production `elabFuncWith`'s typed body is `LowTyped`,
  so production `lowerWith` (#9455's `lowerWith_bTree`) returns exactly `btTcode .i64 bRight`.
* `bBody` (`do i32 { x_0 + x_1; }`, a bare block): the same.
* `bRot` (`x_0.rotl(do i32 { x_1.rotr(x_0); })`, rotations, one inside a block): the same, through
  the rotation-inclusive `elabFuncWith_bTree_lowTyped_all`.

This is the composition of the two lanes' lemmas on fixed trees. It is not the located driver. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeLowBridgeTests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

example (fr : List (String × String × Bool)) (cd : Bool) (fenv : ModuleEnv) (loc : Loc)
    (x0 x1 : Ident) (hx0 : x0.desc = Convert.localName 0) (hx1 : x1.desc = Convert.localName 1)
    (L : Lower.GC.LEnv) (info : TypeInfo) (lst : Lower.LState)
    (hloc : ∀ k : Fin 2,
      lst.locals.lookup (Convert.localName k.val) = some (Convert.localName k.val)) :
    ∃ st, Elab.run fenv (elabFuncWith (configWith fr cd)
        [(some x0, Convert.numType (.int .i64)), (some x1, Convert.numType (.int .i64))]
        [Convert.numType (.int .i64)] [bRight.wax .i64] loc none) =
        .ok ([bRight.typedAt (bRight.wax .i64) 3], st) ∧
      ((Lower.lowerWith (Lower.lanesWith L) (bRight.typedAt (bRight.wax .i64) 3)).run
          ⟨st, info⟩).run lst = .ok (btTcode .i64 bRight, lst) := by
  obtain ⟨st, h, -, -, -, hlow⟩ := elabFuncWith_bTree_lowTyped fr cd fenv .i64 bRight
    (by decide) (by decide) loc loc _ rfl x0 x1 hx0 hx1
  exact ⟨st, h, lowerWith_bTree L _ (hlow info) (by decide) lst hloc⟩

example (fr : List (String × String × Bool)) (cd : Bool) (fenv : ModuleEnv) (loc : Loc)
    (x0 x1 : Ident) (hx0 : x0.desc = Convert.localName 0) (hx1 : x1.desc = Convert.localName 1)
    (L : Lower.GC.LEnv) (info : TypeInfo) (lst : Lower.LState)
    (hloc : ∀ k : Fin 2,
      lst.locals.lookup (Convert.localName k.val) = some (Convert.localName k.val)) :
    ∃ st, Elab.run fenv (elabFuncWith (configWith fr cd)
        [(some x0, Convert.numType (.int .i32)), (some x1, Convert.numType (.int .i32))]
        [Convert.numType (.int .i32)] [bBody.wax .i32] loc none) =
        .ok ([bBody.typedAt (bBody.wax .i32) 3], st) ∧
      ((Lower.lowerWith (Lower.lanesWith L) (bBody.typedAt (bBody.wax .i32) 3)).run
          ⟨st, info⟩).run lst = .ok (btTcode .i32 bBody, lst) := by
  obtain ⟨st, h, -, -, -, hlow⟩ := elabFuncWith_bTree_lowTyped fr cd fenv .i32 bBody
    (by decide) (by decide) loc loc _ rfl x0 x1 hx0 hx1
  exact ⟨st, h, lowerWith_bTree L _ (hlow info) (by decide) lst hloc⟩

/-- Rotations, including one inside a block: `x_0.rotl(do i32 { x_1.rotr(x_0); })`. -/
def bRot : BTree := .bin .rotl (.local 0) (.blk (.bin .rotr (.local 1) (.local 0)))

example (fr : List (String × String × Bool)) (cd : Bool) (fenv : ModuleEnv) (loc : Loc)
    (x0 x1 : Ident) (hx0 : x0.desc = Convert.localName 0) (hx1 : x1.desc = Convert.localName 1)
    (L : Lower.GC.LEnv) (info : TypeInfo) (lst : Lower.LState)
    (hloc : ∀ k : Fin 2,
      lst.locals.lookup (Convert.localName k.val) = some (Convert.localName k.val)) :
    ∃ st, Elab.run fenv (elabFuncWith (configWith fr cd)
        [(some x0, Convert.numType (.int .i32)), (some x1, Convert.numType (.int .i32))]
        [Convert.numType (.int .i32)] [bRot.wax .i32] loc none) =
        .ok ([bRot.typedAt (bRot.wax .i32) 3], st) ∧
      ((Lower.lowerWith (Lower.lanesWith L) (bRot.typedAt (bRot.wax .i32) 3)).run
          ⟨st, info⟩).run lst = .ok (btTcode .i32 bRot, lst) := by
  obtain ⟨st, h, -, -, -, hlow⟩ := elabFuncWith_bTree_lowTyped_all fr cd fenv .i32 bRot
    (by decide) loc loc _ rfl x0 x1 hx0 hx1
  exact ⟨st, h, lowerWith_bTree L _ (hlow info) (by decide) lst hloc⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeLowBridgeTests
