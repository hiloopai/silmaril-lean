module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.I64NegDispatchActual.Defs

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab
open Silmaril.Wasm.Wax.Full.Decompile.Param

private theorem elabDescWith_neg_numeric_arg_local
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

/-- The actual negative `intLitAt64` operand dispatch at successor fuel. -/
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
          #[.root (.valtype ⟨.i64, none⟩), .root v] } }) := by
  obtain ⟨v, hvstr, hv, hrun⟩ := negative_i64_operand_at cfg fuel env s b li hneg
  let j : TypedInstr := .mk (.int (toString (-b.toInt).toNat)) ⟨#[1], li⟩ {}
  have hsize : s.store.nodes.size = 1 := by rw [hs]; rfl
  have hrun' : ((elabAt cfg (fuel + 1) (.mk (.int (toString (-b.toInt).toNat)) li {})).run env).run s =
      .ok (j, { s with store := { s.store with nodes := s.store.nodes.push (.root v) } }) := by
    simpa [j, hsize] using hrun
  have hpush : ({ s with store := { s.store with nodes := s.store.nodes.push (.root v) } }).store =
      { nodes := #[.root (.valtype ⟨.i64, none⟩), .root v] } := by rw [hs]; rfl
  refine ⟨v, hvstr, hv, ?_⟩
  unfold elabAt
  simp only [intLitAt64, hneg, ↓reduceIte]
  convert (elabDescWith_neg_numeric_arg_local cfg (elabAt cfg (fuel + 1)) (elabCheckedAt cfg (fuel + 1))
    env s { s with store := { s.store with nodes := s.store.nodes.push (.root v) } } j
    (.mk (.int (toString (-b.toInt).toNat)) li {}) lo lop v hrun' (by rfl) hv hpush) using 1; simp [hs, j]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param
