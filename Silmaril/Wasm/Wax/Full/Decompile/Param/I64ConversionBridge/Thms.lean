module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.I64ConversionBridge.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamI64ConversionBridge

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab

theorem typeConversion_i64_after_one (env : ModuleEnv) (s : State)
    (v' : TypedInstr) (loc : Loc)
    (hcell : v'.info.cells = #[1])
    (v : InferredType) (hv : v = .number ∨ v = .largeInt)
    (hstore : s.store = { nodes := #[.root (.valtype ⟨.i64, none⟩), .root v] }) :
    ((do
      let c ← typeConversion loc (← one v') (.ascribed .i64)
      pure c).run env).run s =
      .ok (2, { s with store := { s.store with nodes :=
        #[.root (.valtype ⟨.i64, none⟩), .root (.valtype ⟨.i64, none⟩),
          .root (.valtype ⟨.i64, none⟩)] } }) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.typeConversion_i64_after_one env s v' loc hcell v hv hstore

end Silmaril.Wasm.Wax.Full.Decompile.Param
