module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.I64NegDispatchActual.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamI64NegDispatchActual

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab

theorem negative_i64_operand_dispatch
    (cfg : Config) (fuel : Nat) (env : ModuleEnv) (s : State) (b : BitVec 64)
    (lo lop li : Loc) (hneg : b.toInt < 0)
    (hs : s.store = { nodes := #[.root (.valtype ⟨.i64, none⟩)] }) :
    ∃ v, Literal.intType (toString (-b.toInt).toNat) = v ∧
      (v = .number ∨ v = .largeInt) ∧
      ((elabAt cfg (fuel + 2) (intLitAt64 b lo lop li)).run env).run s =
      .ok (.mk (.unOp ⟨.neg, lop⟩
        (.mk (.int (toString (-b.toInt).toNat)) ⟨#[1], li⟩ {})) ⟨#[1], lo⟩ {},
        { s with store := { s.store with nodes :=
          #[.root (.valtype ⟨.i64, none⟩), .root v] } }) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.negative_i64_operand_dispatch cfg fuel env s b lo lop li hneg hs

end Silmaril.Wasm.Wax.Full.Decompile.Param
