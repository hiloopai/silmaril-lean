module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatSingleton.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamFloatSingleton

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.FloatSingleton

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Elab

theorem checkValues_float_to_f32 (cfg : Config) (env : ModuleEnv) (loc : Loc) (s : State)
    (hs : s.store = { nodes := #[.root (.valtype ⟨.f32, none⟩), .root .float] }) :
    ((checkValues (mkHooks cfg) loc #[1] #[0]).run env).run s =
      .ok ((), { s with store :=
        { nodes := #[.root (.valtype ⟨.f32, none⟩), .root (.valtype ⟨.f32, none⟩)] } }) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FloatSingleton.checkValues_float_to_f32 cfg env loc s hs

theorem resolveValType_f32 (env : ModuleEnv) (loc : Loc) (s : State) :
    resolveValType loc .f32 env s = .ok (⟨.f32, none⟩, s) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FloatSingleton.resolveValType_f32 env loc s

theorem elabFuncWith_f32_setup (cfg : Config) (env : ModuleEnv) (body : List (Instr Loc))
    (lf : Loc) :
    Elab.run env (elabFuncWith cfg [] [.f32] body lf none) =
      (((elabFuncWithBody cfg [.f32] body lf none #[0]).run env).run floatElabSetupState).map
        fun (a, s) => (a, s.store) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FloatSingleton.elabFuncWith_f32_setup cfg env body lf

end Silmaril.Wasm.Wax.Full.Decompile.Param.FloatSingleton
