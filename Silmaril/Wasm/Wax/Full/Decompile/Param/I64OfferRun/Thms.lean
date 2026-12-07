module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.I64OfferRun.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamI64OfferRun

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab

theorem i64CastOfferNone_run
    (refs : List (String × String × Bool))
    (rec : Instr Loc → ElabM TypedInstr)
    (chk : IValType → Instr Loc → ElabM TypedInstr)
    (env : ModuleEnv) (st : State) (b : BitVec 64)
    (lo lop li lc : Loc) :
    let offer : ElabM (Option TypedInstr × Unit) :=
      forIn (configWith refs false).lanes (none, ()) (fun (l : ElabLane) _acc => do
        if let some r ← l.run (hooksOf (configWith refs false) rec chk)
            (i64LitAt b lo lop li lc) then
          return .done (some r, ())
        else
          return .yield (none, ()))
    offer.run env st = .ok ((none, ()), st) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.i64CastOfferNone_run refs rec chk env st b lo lop li lc

end Silmaril.Wasm.Wax.Full.Decompile.Param
