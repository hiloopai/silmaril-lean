module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerDriver.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Thms

@[expose] public section

/-! # Proofs: the first lowering-driver stages on the constant template -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

/-! The names of `constAst b` are `Convert.typeName 0` and `Convert.funcName 0`; `Nat.repr` does
not unfold across the module boundary, so the proofs first rewrite them with `typeName_zero` and
`funcName_zero`. -/

/-- `checkTypeNames` keeps its names in `Std.HashSet String`, whose hash (`String.hash`) is
opaque, so the membership tests are discharged with the `HashSet` lemmas rather than by
reduction. -/
theorem checkTypeNames_constAst (b : BitVec 32) :
    Lower.Check.checkTypeNames (constAst b) = .ok () := by
  simp [Lower.Check.checkTypeNames, constAst, typeName_zero, funcName_zero,
    Lower.Check.reservedTypeNames, Decompile.Convert.L, Decompile.Convert.ident,
    Decompile.Convert.stringAttr, Located.noLoc]
  with_unfolding_all rfl

theorem checkModule_constAst (b : BitVec 32) : Lower.Check.checkModule (constAst b) = .ok () := by
  unfold Lower.Check.checkModule
  rw [checkTypeNames_constAst]
  with_unfolding_all rfl

theorem expandSplices_constAst (b : BitVec 32) :
    Lower.expandSplices (constAst b) = .ok (constAst b) := by
  with_unfolding_all rfl

theorem flattenConditionals_constAst (b : BitVec 32) :
    Lower.flattenConditionals (constAst b) = constAst b := by
  with_unfolding_all rfl

theorem collectEnv_constAst (b : BitVec 32) :
    Lower.collectEnv (constAst b) = .ok (constEnvTypes, constEnv) := by
  simp only [constAst, typeName_zero, funcName_zero]
  with_unfolding_all rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param
