module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Defs
public import Silmaril.Wasm.Binaryen.Exe.Encode
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamConstFixedSections

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm
open Silmaril.Wasm.Binaryen.Exe

/-- The type, function and export sections of `constI32` are fixed for every
literal. This theorem stops before the production module bind chain. -/
theorem constI32_fixed_sections (b : BitVec 32) :
    encVec encRecType (constI32 b).types =
        .ok [1, 0x60, 0, 1, 0x7F] ∧
      encSection 1 1 [1, 0x60, 0, 1, 0x7F] =
        .ok [1, 5, 1, 0x60, 0, 1, 0x7F] ∧
      encVec (fun f : Func => pure (encIdx f.type)) (constI32 b).funcs =
        .ok (encU 1 ++ encU 0) ∧
      encSection 3 1 (encU 1 ++ encU 0) =
        .ok ([3] ++ encU (encU 1 ++ encU 0).length ++ (encU 1 ++ encU 0)) ∧
      encVec encExport (constI32 b).exports =
        .ok (encU 1 ++ [3, 114, 117, 110, 0, 0]) ∧
      encSection 7 1 (encU 1 ++ [3, 114, 117, 110, 0, 0]) =
        .ok ([7] ++ encU (encU 1 ++ [3, 114, 117, 110, 0, 0]).length ++
          (encU 1 ++ [3, 114, 117, 110, 0, 0])) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ConstFixedSections.constI32_fixed_sections b

theorem encSection_zero {n : UInt8} {body : List UInt8} :
    encSection n 0 body = .ok [] := by
  unfold encSection
  simp
  rfl

theorem constI32_empty_encoder_inputs (b : BitVec 32) :
    encVec encImport (constI32 b).imports = .ok [0] ∧
      encVec encMemory (constI32 b).memories = .ok [0] ∧
      encVec (fun t : TagType => pure (encTagType t)) (constI32 b).tags = .ok [0] ∧
      encVec encGlobal (constI32 b).globals = .ok [0] ∧
      encVec (encTableWith encExpr) (constI32 b).tables = .ok [0] ∧
      encVec encElem (constI32 b).elems = .ok [0] ∧
      encVec encData (constI32 b).data = .ok [0] ∧
      encU32 (constI32 b).data.length = .ok [0] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ConstFixedSections.constI32_empty_encoder_inputs b

end Silmaril.Wasm.Wax.Full.Decompile.Param
