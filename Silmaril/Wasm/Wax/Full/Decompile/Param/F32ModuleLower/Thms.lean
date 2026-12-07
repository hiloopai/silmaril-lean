module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.F32ModuleLower.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Num.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Compile.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamF32ModuleLower

/-! # The decompiled `f32` constant module: lowering and compile to Core, at the AST level

All of these are production equations with **no premise**, for every `b : BitVec 32`: both signs,
zeros, subnormals, normals, infinities and NaN payloads.

* `f32LitAt_dummy`, `constF32AstAt_dummy`: at `Loc.dummy`, the located body and template are
  exactly the decompiler's `Convert.floatLit .f32 b` and `constModuleAst .f32 (Convert.floatLit
  .f32 b)`. The body equation uses the sign-split equations `floatLit_f32_pos/neg` (#9378).
* `lowerModuleAll_constF32AstAt`, `lowerModule_constF32AstAt`: production
  `Lower.lowerModuleAll (constF32AstAt b ls lc) {}` and `Lower.lowerModule` return exactly
  `constF32Lowered (f32Text b)` at **any** locations `ls`, `lc`. `f32Text b` is the decompiler's
  sign-and-magnitude text. The proof is the `i64` driver reduction (`LowerDriverI64`,
  `LowerI64Out`) instantiated at `f32`, with the elaboration call discharged by
  `F32BodyElab.elabFuncWith_constF32` and the body lowered by `F32CastLower`/`F32NegCastLower`.
* `resolveToCore_constF32Lowered`: the lowered module resolves to exactly `constF32 b`. It reuses
  the merged reader result `floatBits_decompiled` (#8728); no decoder proof is added.
* `compileCore_constF32AstAt`, `compileCore_constF32`: hence `RoundTrip.compileCore` of the
  template, at any locations and at the decompiler's own AST, is `.ok (constF32 b)`. This
  discharges both premises of `FloatCompile.compileCore_constF32_of` (`hL`, `hR`).
* `lowerModule_constF32`: the `Loc.dummy` instance on the decompiler's own AST.

**Not covered:** text parsing. `RoundTrip.pipeline (constF32 b)` additionally needs the parser
step `Task.exprF32Lit`, which stays with its owner. A pipeline wrapper would carry that as its
only premise; it is not stated here. f64 is not covered either.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.F32ModuleLower

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

theorem f32LitAt_dummy (b : BitVec 32) :
    F32BodyElab.f32LitAt b Loc.dummy Loc.dummy Loc.dummy Loc.dummy = Convert.floatLit .f32 b :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F32ModuleLower.f32LitAt_dummy b

theorem constF32AstAt_dummy (b : BitVec 32) :
    constF32AstAt b .dummy Loc.dummy = constModuleAst .f32 (Convert.floatLit .f32 b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F32ModuleLower.constF32AstAt_dummy b

theorem lowerModuleAll_constF32AstAt (b : BitVec 32) (ls : ConstLocs) (lc : Loc) :
    Lower.lowerModuleAll (constF32AstAt b ls lc) {} =
      .ok (constF32Lowered (f32Text b),
        [.leaf 0, .func 0 (Lower.stmtNodes (fun _ _ => none) [])], true, [], []) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F32ModuleLower.lowerModuleAll_constF32AstAt b ls lc

theorem lowerModule_constF32AstAt (b : BitVec 32) (ls : ConstLocs) (lc : Loc) :
    Lower.lowerModule (constF32AstAt b ls lc) = .ok (constF32Lowered (f32Text b)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F32ModuleLower.lowerModule_constF32AstAt b ls lc

theorem lowerModule_constF32 (b : BitVec 32) :
    Lower.lowerModule (constModuleAst .f32 (Convert.floatLit .f32 b)) =
      .ok (constF32Lowered (f32Text b)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F32ModuleLower.lowerModule_constF32 b

theorem resolveToCore_constF32Lowered (b : BitVec 32) :
    resolveToCore (constF32Lowered (f32Text b)) = .ok (constF32 b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F32ModuleLower.resolveToCore_constF32Lowered b

theorem compileCore_constF32AstAt (b : BitVec 32) (ls : ConstLocs) (lc : Loc) :
    RoundTrip.compileCore (constF32AstAt b ls lc) = .ok (constF32 b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F32ModuleLower.compileCore_constF32AstAt b ls lc

/-- **The decompiled `f32` constant module compiles back to `constF32 b`**, every `b`. -/
theorem compileCore_constF32 (b : BitVec 32) :
    RoundTrip.compileCore (constModuleAst .f32 (Convert.floatLit .f32 b)) = .ok (constF32 b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F32ModuleLower.compileCore_constF32 b

end Silmaril.Wasm.Wax.Full.Decompile.Param.F32ModuleLower
