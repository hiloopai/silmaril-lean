module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerDriverConst.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatSignedLocated.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Num.Defs

/-! # The `f64` constant template with explicit locations

`constModuleAst .f64 (Convert.floatLit .f64 b)` is the decompiled `f64.const b` module.
`constF64AstAt b ls` is the same module with every location one of the eleven `ConstLocs` slots
(shared with the `i32`, `i64` and `f32` templates). Every hint is `{}`. The body is
`signedFloatAt (floatNeg 11 52 b) (floatMag 11 52 b) ls.lo ls.lop ls.li`. There is no
ascription, so there is no extra cast location.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.F64ParseLocated

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.FloatSignedLocated

/-- The declared type `t_0 = fn() -> f64`. -/
def constF64Type : SubType := ⟨.func ⟨[], [.f64]⟩, none, true, none, none⟩

/-- The `f64` constant template with the locations `ls`. -/
def constF64AstAt (b : BitVec 64) (ls : ConstLocs) : Module Loc :=
  [⟨.type_ [⟨(⟨"t_0", ls.tyId⟩, constF64Type), ls.tyEntry⟩], ls.tyField⟩,
   ⟨.func ⟨"f_0", ls.fnId⟩ (some ⟨"t_0", ls.fnTy⟩) (some ⟨[], [.f64]⟩)
      (none, [signedFloatAt (floatNeg 11 52 b.toNat) (floatMag 11 52 b.toNat) ls.lo ls.lop ls.li])
      [exportRunAt ls.attrVal ls.attrSpan], ls.fnField⟩]

end Silmaril.Wasm.Wax.Full.Decompile.Param.F64ParseLocated
