module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeWriter.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeValid.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamSTreeCompile

/-! # Production `Pipeline.compile` on nested `STree` bodies, **conditional** on parse and lowering

**This is not an end-to-end theorem.** `compile_st_of` takes as hypotheses the exact equations of
the two stages that other lanes prove:
* the parse: `parseBytes src = .ok p`, and `p` has no open conditions. The source parse is
  814cafae's lane, using #9770's `StmtRT`;
* lowering: `Lower.lowerModule p (Pipeline.moduleOptions {}) = .ok (oneFuncLowered .i32
  (stTcode e))`. This is 2e134656's driver (#9808), with ea3013a5's typed-body lowering.

From them, the rest is proved, with no fuel premise:
* `compile_of_parse` (#9787) unfolds production `Pipeline.compile`;
* `toOutput_of_lower_st` (#9810) gives resolve and the validator, producing `stOut e`;
* `stOut_writer` (#9777) gives the writer's bytes and exact Core read-back.

The conclusion is that production `Pipeline.compile {} src` returns `frameBytes (stBodyBytes e)`,
which decodes to exactly `treeMod .i32 (stCode e)`. This is Core-level read-back, not byte
identity. The only further hypothesis is the code-section size `stLen e + 8 < 2 ^ 32`.

Discharging the parse and lowering hypotheses is a separate final corollary, once those theorems
are on `main`. It will carry whatever bounds they keep.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.STreeCompile

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.OneFuncWriter Silmaril.Wasm.Wax.Full.Decompile.Param.STreeWriter

/-- **Production compilation, conditional on the parse and lowering equations.** -/
theorem compile_st_of {src : ByteArray} {p : Module Loc} {e : STree}
    (hp : parseBytes src = .ok p) (hc : Pipeline.openConds p = [])
    (hL : Lower.lowerModule p (Pipeline.moduleOptions {}) = .ok (oneFuncLowered .i32 (stTcode e)))
    (hsz : stLen e + 8 < 2 ^ 32) :
    Pipeline.compile {} src = .ok ⟨(frameBytes (stBodyBytes e)).toArray⟩ ∧
      Silmaril.Wasm.Binary.Core.Decode.decodeModule ⟨(frameBytes (stBodyBytes e)).toArray⟩ =
        .ok (treeMod .i32 (stCode e)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.STreeCompile.compile_st_of hp hc hL hsz

end Silmaril.Wasm.Wax.Full.Decompile.Param.STreeCompile
