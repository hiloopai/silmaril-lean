module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerConstOut.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerGlobals.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerFieldCtx.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamLowerConstOut

/-! # The post-pass on the canonical lowered constant output

For the constant template's expected canonical lowered fields, the type field of `t_0` and
`constFuncField s` (the function `f_0` whose body is `i32.const s`), for every `b` and `s`:

* `recSentinel_const`: the `rec`-sentinel check passes (the only type reference is `t_0`);
* `synthesizedFields_const`: no synthesized type and no declarative element segment.

Premise-free equations on the production definitions, checked by the kernel, about the expected
canonical output only: they do not claim that the lowering produces `constFuncField s` (that is
the elaboration lane's `Elab.run` / `lowerFuncWith` result, composed separately).
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

theorem recSentinel_const (b : BitVec 32) (s : String) :
    recSentinel [constTypesField (constFieldCtx b).info.remap, constFuncField s] = .ok () :=
  Proofs.Wasm.Wax.Full.Decompile.Param.recSentinel_const b s

theorem synthesizedFields_const (b : BitVec 32) (s : String) :
    Lower.synthesizedFields (constFieldCtx b).info.remap []
      [constTypesField (constFieldCtx b).info.remap, constFuncField s] = [] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.synthesizedFields_const b s

end Silmaril.Wasm.Wax.Full.Decompile.Param
