module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.I64NegDispatchStage.Defs

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab
open Silmaril.Wasm.Wax.Full.Decompile.Param

/-- The built-in unary-negation arm for an arbitrary recursive operand. -/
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
      .ok (.mk (.unOp ⟨.neg, lop⟩ v') ⟨#[1], lo⟩ {}, s1) := by
  unfold elabDescWith
  simp only [Instr.desc, ReaderT.run, StateT.run, ReaderT.bind, StateT.bind, bind]
  have hrec' : rec arg env s = .ok (v', s1) := hrec
  rw [hrec']
  simp only [Except.bind]
  have hone : one v' env s1 = .ok (1, s1) := by
    unfold one
    simp [hcell, pure, ReaderT.pure, StateT.pure, Except.pure]
  rw [hone]
  simp
  have htype : typeUnOp ⟨.neg, lop⟩ 1 env s1 = .ok (1, s1) :=
    Silmaril.Wasm.Wax.Full.Decompile.Param.typeUnOp_neg_numeric_root env s1 lop v hstore hv
  rw [htype]
  rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param
