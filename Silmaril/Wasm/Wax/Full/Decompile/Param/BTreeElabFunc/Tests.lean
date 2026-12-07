module

import Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeElabFunc.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.EBlock.Thms

/-! # `BTree` function elaboration: the source lane's representatives, every premise discharged

Each holds for any locations of the parameter names `x_0`, `x_1` and of the function:
* `bRight` (`x_0 - do i64 { x_1 * x_0; }`), a block as a right operand;
* `bBody` (`do i32 { x_0 + x_1; }`), a bare block as the body, which is checked against `i32`;
* `bRep`, a nested block as a left operand. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeElabFuncTests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

example (fr : List (String × String × Bool)) (cd : Bool) (fenv : ModuleEnv) (loc : Loc)
    (x0 x1 : Ident) (hx0 : x0.desc = Convert.localName 0) (hx1 : x1.desc = Convert.localName 1) :
    ∃ st, Elab.run fenv (elabFuncWith (configWith fr cd)
        [(some x0, Convert.numType (.int .i64)), (some x1, Convert.numType (.int .i64))]
        [Convert.numType (.int .i64)] [bRight.wax .i64] loc none) =
      .ok ([bRight.typedAt (bRight.wax .i64) 3], st) ∧ st.nodes.size = 7 := by
  obtain ⟨st, h, hsz, -⟩ := elabFuncWith_bTree fr cd fenv .i64
    (BTree.shaped_wax .i64 bRight (by decide)) (by decide) loc x0 x1 hx0 hx1
  exact ⟨st, h, by rw [hsz]; rfl⟩

example (fr : List (String × String × Bool)) (cd : Bool) (fenv : ModuleEnv) (loc : Loc)
    (x0 x1 : Ident) (hx0 : x0.desc = Convert.localName 0) (hx1 : x1.desc = Convert.localName 1) :
    ∃ st, Elab.run fenv (elabFuncWith (configWith fr cd)
        [(some x0, Convert.numType (.int .i32)), (some x1, Convert.numType (.int .i32))]
        [Convert.numType (.int .i32)] [bBody.wax .i32] loc none) =
      .ok ([bBody.typedAt (bBody.wax .i32) 3], st) ∧ st.nodes.size = 6 := by
  obtain ⟨st, h, hsz, -⟩ := elabFuncWith_bTree fr cd fenv .i32
    (BTree.shaped_wax .i32 bBody (by decide)) (by decide) loc x0 x1 hx0 hx1
  exact ⟨st, h, by rw [hsz]; rfl⟩

example (fr : List (String × String × Bool)) (cd : Bool) (fenv : ModuleEnv) (loc : Loc)
    (x0 x1 : Ident) (hx0 : x0.desc = Convert.localName 0) (hx1 : x1.desc = Convert.localName 1) :
    ∃ st, Elab.run fenv (elabFuncWith (configWith fr cd)
        [(some x0, Convert.numType (.int .i32)), (some x1, Convert.numType (.int .i32))]
        [Convert.numType (.int .i32)] [bRep.wax .i32] loc none) =
      .ok ([bRep.typedAt (bRep.wax .i32) 3], st) ∧ st.nodes.size = 8 := by
  obtain ⟨st, h, hsz, -⟩ := elabFuncWith_bTree fr cd fenv .i32
    (BTree.shaped_wax .i32 bRep (by decide)) (by decide) loc x0 x1 hx0 hx1
  exact ⟨st, h, by rw [hsz]; rfl⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeElabFuncTests
