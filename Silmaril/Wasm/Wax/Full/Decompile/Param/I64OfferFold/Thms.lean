module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.I64OfferFold.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamI64OfferFold

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab

theorem i64CastOfferNone
    (refs : List (String × String × Bool))
    (rec : Instr Loc → ElabM TypedInstr)
    (chk : IValType → Instr Loc → ElabM TypedInstr)
    (env : ModuleEnv) (st : State) (b : BitVec 64)
    (lo lop li lc : Loc) (hints : Hints) :
    ((forIn (configWith refs false).lanes (none, ()) (fun (l : ElabLane)
      (_acc : Option TypedInstr × Unit) => do
        if let some r ← l.run (hooksOf (configWith refs false) rec chk)
            (i64LitAt b lo lop li lc) then
          return .done (some r, ())
        else
          return .yield (none, ())) env).run st) = .ok ((none, ()), st) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.i64CastOfferNone refs rec chk env st b lo lop li lc hints

end Silmaril.Wasm.Wax.Full.Decompile.Param
