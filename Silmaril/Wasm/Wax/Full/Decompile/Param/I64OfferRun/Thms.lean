module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.I64OfferRun.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamI64OfferRun

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab

theorem i64CastElabDescWith
    (refs : List (String × String × Bool))
    (rec : Instr Loc → ElabM TypedInstr)
    (chk : IValType → Instr Loc → ElabM TypedInstr)
    (env : ModuleEnv) (s s1 : State) (v' : TypedInstr) (v : InferredType)
    (b : BitVec 64) (lo lop li lc : Loc)
    (hrec : ((rec (intLitAt64 b lo lop li)).run env).run s = .ok (v', s1))
    (hcell : v'.info.cells = #[1])
    (hv : v = .number ∨ v = .largeInt)
    (hstore : s1.store = { nodes := #[.root (.valtype ⟨.i64, none⟩), .root v] }) :
    ((elabDescWith (configWith refs false) rec chk (i64LitAt b lo lop li lc)).run env).run s =
      .ok (.mk (.cast v' (.ascribed .i64)) ⟨#[2], lc⟩ {},
        { s1 with store := { s1.store with nodes :=
          #[.root (.valtype ⟨.i64, none⟩), .root (.valtype ⟨.i64, none⟩),
            .root (.valtype ⟨.i64, none⟩)] } }) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.i64CastElabDescWith refs rec chk env s s1 v' v b lo lop li lc hrec hcell hv hstore

theorem i64Cast_negative_dispatch
    (refs : List (String × String × Bool)) (fuel : Nat)
    (env : ModuleEnv) (s : State) (b : BitVec 64)
    (lo lop li lc : Loc) (hneg : b.toInt < 0)
    (hs : s.store = { nodes := #[.root (.valtype ⟨.i64, none⟩)] }) :
    ((elabAt (configWith refs false) (fuel + 3) (i64LitAt b lo lop li lc)).run env).run s =
      .ok (.mk (.cast
        (.mk (.unOp ⟨.neg, lop⟩
          (.mk (.int (toString (-b.toInt).toNat)) ⟨#[1], li⟩ {})) ⟨#[1], lo⟩ {})
        (.ascribed .i64)) ⟨#[2], lc⟩ {},
        { s with store := { s.store with nodes :=
          #[.root (.valtype ⟨.i64, none⟩), .root (.valtype ⟨.i64, none⟩),
            .root (.valtype ⟨.i64, none⟩)] } }) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.i64Cast_negative_dispatch refs fuel env s b lo lop li lc hneg hs

end Silmaril.Wasm.Wax.Full.Decompile.Param
