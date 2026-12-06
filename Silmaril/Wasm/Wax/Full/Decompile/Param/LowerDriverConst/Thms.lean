module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerDriverConst.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Compile.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Literal.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamLowerDriverConst

/-! # The lowering driver on the constant template

`lowerModule_constAst_of`: production `Lower.lowerModule (constAst b)` returns exactly
`constLowered (intSpelling b)`, for every `b : BitVec 32` (the minimum included), with one
explicit premise, the elaboration witness `Task.constElabWitness b`. No other premise remains:
the driver passes (`lowerModuleAll_constAst_out`), the function field
(`lowerFuncWith_typedIntLit`, whose negative branch is the signed `negFits 32` bound), the
recursion-group check and the synthesized types (`recSentinel_const`,
`synthesizedFields_const`) are all proved on the production definitions.

`lowerModuleAll_constAst_of` is the same with the provenance pieces and owner flags.

The witness is outstanding: it is the elaboration lane's, and is not assumed anywhere else.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

theorem lowerModuleAll_constAst_of (b : BitVec 32) (hW : Task.constElabWitness b) :
    Lower.lowerModuleAll (constAst b) {} =
      .ok (constLowered (Decompile.Literal.intSpelling b),
        [.leaf 0, .func 0 (Lower.stmtNodes (fun _ _ => none) [])], true, [], []) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.lowerModuleAll_constAst_of b hW

theorem lowerModule_constAst_of (b : BitVec 32) (hW : Task.constElabWitness b) :
    Lower.lowerModule (constAst b) = .ok (constLowered (Decompile.Literal.intSpelling b)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.lowerModule_constAst_of b hW

end Silmaril.Wasm.Wax.Full.Decompile.Param
