module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.ConstEncCodesThms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ConstCodeSectionThms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamConstCodeCompose

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Binaryen.Exe

/-- One deterministic encoded-expression witness feeds both the production
code vector and code-section equations. -/
theorem constI32_codes_section_eq (b : BitVec 32) :
    ∃ body, encExpr [.intConst .i32 b] = .ok body ∧
      encVec encCode (constI32 b).funcs =
        .ok (encU 1 ++ encU ([0] ++ body).length ++ ([0] ++ body)) ∧
      encSection 10 1 (encU 1 ++ encU ([0] ++ body).length ++ ([0] ++ body)) =
        .ok ([10] ++ encU (encU 1 ++ encU ([0] ++ body).length ++ ([0] ++ body)).length ++
          (encU 1 ++ encU ([0] ++ body).length ++ ([0] ++ body))) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ConstCodeCompose.constI32_codes_section_eq b

end Silmaril.Wasm.Wax.Full.Decompile.Param
