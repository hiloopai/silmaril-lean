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

theorem elabFuncWithBody_i64_single (cfg : Config) (env : ModuleEnv) (lf : Loc) (i : Instr Loc)
    (j : TypedInstr) (c : Cell) (s2 : State)
    (hseq : ((seqWith (elabWith cfg) [i] (some (⟨.i64, none⟩, elabCheckedWith cfg))).run env).run
      constI64ElabSeqState = .ok (([j], #[c], true), s2))
    (hj : j.info.cells = #[c])
    (ht : s2.store.get c = .number ∨ s2.store.get c = .largeInt)
    (hr : s2.store.get 0 = .valtype ⟨.i64, none⟩)
    (hl : s2.labels = constI64ElabSeqState.labels) :
    ((elabFuncWithBody cfg [.i64] [i] lf none #[0]).run env).run constI64ElabSetupState =
      .ok ([j], { { s2 with labels := [], locals := [] } with
        store := s2.store.set c (.valtype ⟨.i64, none⟩) }) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.elabFuncWithBody_i64_single cfg env lf i j c s2 hseq hj ht hr hl

end Silmaril.Wasm.Wax.Full.Decompile.Param
