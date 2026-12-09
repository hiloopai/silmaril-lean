module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumSource.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ParseString.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.I64ModuleParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.F32ModuleParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatModuleParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Num.Thms

@[expose] public section

/-! # Proofs: the source prefix of the canonical `run()` constant module, at every numeric type

By cases on the type, from the four per-type theorems: `sourcePrefix_constI32`,
`sourcePrefix_constI64`, `sourcePrefix_constF32` and `sourcePrefix_constF64`. At `i32` the module
and AST are `constI32 b` and `constAst b` by definition (`constI32_eq`,
`constAst_eq_constModuleAst`).
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumSource

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

theorem sourcePrefix_constNum : ∀ (t : Silmaril.Wasm.NumType) (b : BitVec t.width),
    (RoundTrip.sourcePrefix (constModule (.num t) (numConst t b))).map (relocModule Loc.dummy) =
      .ok (constModuleAst (numWaxType t) (numLit t b))
  | .int .i32, b => sourcePrefix_constI32 b
  | .int .i64, b => sourcePrefix_constI64 b
  | .float .f32, b => sourcePrefix_constF32 b
  | .float .f64, b => sourcePrefix_constF64 b

theorem decompile_constNum : ∀ (t : Silmaril.Wasm.NumType) (b : BitVec t.width),
    Convert.decompile (constModule (.num t) (numConst t b)) =
      .ok (constModuleAst (numWaxType t) (numLit t b))
  | .int .i32, b => decompile_constI32 b
  | .int .i64, b => decompile_constI64 b
  | .float .f32, b => decompile_constF32 b
  | .float .f64, b => decompile_constF64 b

theorem sourcePrefix_constNum_sameUpToLoc (t : Silmaril.Wasm.NumType) (b : BitVec t.width) :
    ∃ p, RoundTrip.sourcePrefix (constModule (.num t) (numConst t b)) = .ok p ∧
      SameUpToLoc p (constModuleAst (numWaxType t) (numLit t b)) := by
  have h := sourcePrefix_constNum t b
  cases hs : RoundTrip.sourcePrefix (constModule (.num t) (numConst t b)) with
  | error e => rw [hs] at h; cases h
  | ok p =>
    rw [hs] at h
    refine ⟨p, rfl, (sameUpToLoc_iff Loc.dummy).mpr ?_⟩
    have hp : relocModule Loc.dummy p = constModuleAst (numWaxType t) (numLit t b) := by
      simpa [Except.map] using h
    rw [← hp, relocModule_relocModule]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumSource
