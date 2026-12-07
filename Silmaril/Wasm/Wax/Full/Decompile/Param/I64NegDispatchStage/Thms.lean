module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.I64NegDispatchStage.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamI64NegDispatchStage

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab

theorem elabDescWith_neg_numeric_arg
    (cfg : Config) (rec : Instr Loc → ElabM TypedInstr)
    (chk : IValType → Instr Loc → ElabM TypedInstr)
    (env : ModuleEnv) (s s1 : State) (v' : TypedInstr)
    (arg : Instr Loc) (lo lop : Loc) (v : InferredType)
    (hrec : ((rec arg).run env).run s = .ok (v', s1))
    (hcell : v'.info.cells = #[1])
    (hv : v = .number ∨ v = .largeInt)
    (hstore : s1.store = { nodes := #[.root (.valtype ⟨.i64, none⟩), .root v] }) :
    ((elabDescWith cfg rec chk (.mk (.unOp ⟨.neg, lop⟩ arg) lo {})).run env).run s =
      .ok (.mk (.unOp ⟨.neg, lop⟩ v') ⟨#[1], lo⟩ {}, s1) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.elabDescWith_neg_numeric_arg cfg rec chk env s s1 v' arg lo lop v hrec hcell hv hstore


end Silmaril.Wasm.Wax.Full.Decompile.Param
