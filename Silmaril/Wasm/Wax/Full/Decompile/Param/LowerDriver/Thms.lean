module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerDriver.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamLowerDriver

/-! # The first lowering-driver stages on the constant template

`Lower.lowerModuleAll m` starts with `expandSplices`, `Check.checkModule`, `flattenConditionals`
and `collectEnv`. For the decompiler's constant template `constAst b`, for **every** `b`, these
are exact equations proved by unfolding and rewriting, with no evaluation premise:

* `expandSplices_constAst`: no splice to expand; the module is unchanged;
* `checkModule_constAst`: the syntactic module checks succeed;
* `flattenConditionals_constAst`: no conditional; the module is unchanged;
* `collectEnv_constAst`: the types and environment are exactly `constEnvTypes` and `constEnv`.

**Why `checkModule` did not reduce.** `Check.checkTypeNames` tracks names in
`Std.HashSet String`, and `String.hash` is an `opaque` constant, so the membership tests are
stuck for definitional unfolding. The proof discharges them with the `HashSet` lemmas
(`simp`), then closes the rest by unfolding. No production definition changes.

The later driver stages (`checkFeatures`, the declared features, `lowerFields` and the rest)
are not stated here.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

theorem expandSplices_constAst (b : BitVec 32) :
    Lower.expandSplices (constAst b) = .ok (constAst b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.expandSplices_constAst b

theorem checkModule_constAst (b : BitVec 32) : Lower.Check.checkModule (constAst b) = .ok () :=
  Proofs.Wasm.Wax.Full.Decompile.Param.checkModule_constAst b

theorem flattenConditionals_constAst (b : BitVec 32) :
    Lower.flattenConditionals (constAst b) = constAst b :=
  Proofs.Wasm.Wax.Full.Decompile.Param.flattenConditionals_constAst b

theorem collectEnv_constAst (b : BitVec 32) :
    Lower.collectEnv (constAst b) = .ok (constEnvTypes, constEnv) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.collectEnv_constAst b

/-- The concrete instance named in the lowering lane: the literal `7`. -/
theorem checkModule_constAst_seven :
    Lower.Check.checkModule (constAst (BitVec.ofInt 32 7)) = .ok () :=
  checkModule_constAst _

end Silmaril.Wasm.Wax.Full.Decompile.Param
