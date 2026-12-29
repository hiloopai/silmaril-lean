module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.F64BodyElab.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamF64BodyElab

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.F64BodyElab

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab

theorem elabFuncWithBody_f64_single (cfg : Config) (env : ModuleEnv) (lf : Loc) (i : Instr Loc)
    (j : TypedInstr) (s2 : State)
    (hseq : ((seqWith (elabWith cfg) [i] (some (⟨.f64, none⟩, elabCheckedWith cfg))).run env).run
      f64ElabSeqState = .ok (([j], #[1], true), s2))
    (hj : j.info.cells = #[1]) (hs : s2.store = f64BodyStore)
    (hl : s2.labels = f64ElabSeqState.labels) :
    ((elabFuncWithBody cfg [.f64] [i] lf none #[0]).run env).run f64ElabSetupState =
      .ok ([j], { s2 with labels := [], locals := [], store := f64ResultStore }) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F64BodyElab.elabFuncWithBody_f64_single
    cfg env lf i j s2 hseq hj hs hl

end Silmaril.Wasm.Wax.Full.Decompile.Param.F64BodyElab
