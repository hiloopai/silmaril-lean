module

import Silmaril.Wasm.Wax.Full.Decompile.Param.CExprKTrees.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesRender.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.CExprKTrees.Thms
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesRender.Defs

/-! # `KTree` modules through the `CExpr` source family

* Kernel-checked instances of `parseBytes_lower_resolve_validate_c` and `parseBytes_toOutput_c` on two mutually recursive
  `i32` functions with a literal, an operator and calls; every premise is discharged by `decide`.
* Executable evidence (`#guard`, interpreter only): the `CExpr` field texts are exactly the
  profile's own `ktreesText`; and `toC` sends a two-argument call to a one-element tail. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.CExprKTreesTests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.CExprKTrees

/-- `f_0(x_0, x_1) = f_1(x_0, 7)` and `f_1(x_0, x_1) = x_0 + f_0(x_1, x_0)`, both `i32`. -/
abbrev good : List (String × KFn) :=
  [("a", ⟨.i32, .call 1 (.param 0) (.lit 7)⟩),
   ("b", ⟨.i32, .bin .add (.param 0) (.call 0 (.param 1) (.param 0))⟩)]

example : ∃ s p o, Render.render (ktreesAst good) = .ok s ∧ parseBytes s.toUTF8 = .ok p ∧
    relocModule Loc.dummy p = ktreesAst good ∧ Lower.lowerModule p = .ok (ktreesLowered good) ∧
    Resolve.module_ {} (ktreesLowered good) = .ok o ∧ ∀ cd, Pipeline.validate cd o = .ok () :=
  parseBytes_lower_resolve_validate_c good (by decide) (by decide) (by decide)

example : ∃ s p o, Render.render (ktreesAst good) = .ok s ∧ parseBytes s.toUTF8 = .ok p ∧
    Pipeline.toOutput {} p = .ok o ∧ Resolve.module_ {} (ktreesLowered good) = .ok o :=
  parseBytes_toOutput_c good (by decide) (by decide) (by decide)

#guard String.join ((ktreesRts good).map (·.2)) == ktreesText good

#guard (toC (.call 1 (.param 0) (.lit 7) : KTree .i32)).size == 4

end Silmaril.Wasm.Wax.Full.Decompile.Param.CExprKTreesTests
