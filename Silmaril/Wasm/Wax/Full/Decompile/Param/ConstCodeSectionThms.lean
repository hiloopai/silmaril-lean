module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Defs
public import Silmaril.Wasm.Binaryen.Exe.Encode
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamConstCodeSection

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Binaryen.Exe

/-- The production code section for `constI32` after the body witness is
chosen. The payload-length guard is discharged from the signed body bound. -/
theorem constI32_codeSection_eq (b : BitVec 32) :
    ∃ body, encExpr [.intConst .i32 b] = .ok body ∧
      encSection 10 1 (encU 1 ++ encU ([0] ++ body).length ++ ([0] ++ body)) =
        .ok ([10] ++ encU (encU 1 ++ encU ([0] ++ body).length ++ ([0] ++ body)).length ++
          (encU 1 ++ encU ([0] ++ body).length ++ ([0] ++ body))) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ConstCodeSection.constI32_codeSection_eq b

end Silmaril.Wasm.Wax.Full.Decompile.Param
