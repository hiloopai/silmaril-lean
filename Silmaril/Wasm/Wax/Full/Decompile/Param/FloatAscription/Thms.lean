module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatSingleton.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamFloatAscription

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.FloatAscription

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab

theorem typeConversion_f32_root (env : ModuleEnv) (s : State) (v : InferredType)
    (loc : Loc) (hstore : s.store = { nodes := #[.root (.valtype ⟨.f32, none⟩), .root v] })
    (hv : v = .float) :
    ((typeConversion loc 1 (.ascribed .f32)).run env).run s =
      .ok (2, { s with store := { s.store with nodes :=
        #[.root (.valtype ⟨.f32, none⟩), .root (.valtype ⟨.f32, none⟩),
          .root (.valtype ⟨.f32, none⟩)] } }) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FloatAscription.typeConversion_f32_root
    env s v loc hstore hv

end Silmaril.Wasm.Wax.Full.Decompile.Param.FloatAscription
