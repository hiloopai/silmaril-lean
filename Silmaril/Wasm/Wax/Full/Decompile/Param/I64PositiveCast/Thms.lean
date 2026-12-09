module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.I64PositiveCast.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamI64PositiveCast

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab

theorem i64Cast_positive_dispatch
    (refs : List (String × String × Bool)) (fuel : Nat)
    (env : ModuleEnv) (s : State) (b : BitVec 64)
    (lo lop li lc : Loc) (hpos : ¬ b.toInt < 0)
    (hs : s.store = { nodes := #[.root (.valtype ⟨.i64, none⟩)] }) :
    ((elabAt (configWith refs false) (fuel + 3) (i64LitAt b lo lop li lc)).run env).run s =
      .ok (.mk (.cast
        (.mk (.int (toString b.toInt.toNat)) ⟨#[1], lo⟩ {})
        (.ascribed .i64)) ⟨#[2], lc⟩ {},
        { s with store := { s.store with nodes :=
          #[.root (.valtype ⟨.i64, none⟩), .root (.valtype ⟨.i64, none⟩),
            .root (.valtype ⟨.i64, none⟩)] } }) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.i64Cast_positive_dispatch refs fuel env s b lo lop li lc hpos hs

end Silmaril.Wasm.Wax.Full.Decompile.Param
