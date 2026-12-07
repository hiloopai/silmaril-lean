module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.I64ElabFrame.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamI64ElabFrame

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab

theorem resolveValType_i64 (env : ModuleEnv) (loc : Loc) (s : State) :
    resolveValType loc .i64 env s = .ok (⟨.i64, none⟩, s) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.resolveValType_i64 env loc s

theorem elabFuncWith_i64_setup (cfg : Config) (env : ModuleEnv) (body : List (Instr Loc))
    (lf : Loc) :
    Elab.run env (elabFuncWith cfg [] [.i64] body lf none) =
      (((elabFuncWithBody cfg [.i64] body lf none #[0]).run env).run constI64ElabSetupState).map
        fun (a, s) => (a, s.store) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.elabFuncWith_i64_setup cfg env body lf

end Silmaril.Wasm.Wax.Full.Decompile.Param
