module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.I64NegElabStage.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.I64NegTypeUn.Thms

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab
open Silmaril.Wasm.Wax.Full.Decompile.Param

/-! This is the built-in unary-negation arm after the recursive operand callback succeeds.
The theorem does not select a dispatcher branch or prove the recursive callback. -/
theorem elabDescWith_neg_numeric
    (cfg : Config) (rec : Instr Loc → ElabM TypedInstr)
    (chk : IValType → Instr Loc → ElabM TypedInstr)
    (env : ModuleEnv) (s s1 : State) (v' : TypedInstr)
    (b : BitVec 64) (lo lop li : Loc) (v : InferredType)
    (hrec : ((rec (intLitAt64 b lo lop li)).run env).run s = .ok (v', s1))
    (hcell : v'.info.cells = #[1])
    (hv : v = .number ∨ v = .largeInt)
    (hstore : s1.store = { nodes := #[.root (.valtype ⟨.i64, none⟩), .root v] }) :
    ((elabDescWith cfg rec chk
      (.mk (.unOp ⟨.neg, lop⟩ (intLitAt64 b lo lop li)) lo {})).run env).run s =
      .ok (.mk (.unOp ⟨.neg, lop⟩ v') ⟨#[1], lo⟩ {}, s1) := by
  unfold elabDescWith
  simp only [Instr.desc, ReaderT.run, StateT.run, ReaderT.bind, StateT.bind, bind]
  have hrec' : rec (intLitAt64 b lo lop li) env s = .ok (v', s1) := hrec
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
