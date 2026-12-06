module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeLower.ElabIntStage.Thms

set_option linter.unusedSimpArgs false

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ConstWitnessNegDispatch

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Elab

theorem neg_dispatch_number
    (cfg : Config) (rec : Instr Loc → ElabM TypedInstr)
    (chk : IValType → Instr Loc → ElabM TypedInstr)
    (s : String) (lop li : Loc) (env : ModuleEnv) (st st1 : State) (inner : TypedInstr)
    (hinner : (rec (.mk (.int s) li {}) env st) = .ok (inner, st1))
    (hcell : inner.info.cells = #[st.store.nodes.size])
    (hnumber : st1.store.get st.store.nodes.size = .number) :
    (Elab.elabDescWith cfg rec chk
      (.mk (.unOp ⟨.neg, lop⟩ (.mk (.int s) li {})) lop {} ) env st) =
      .ok (.mk (.unOp ⟨.neg, lop⟩ inner) ⟨#[st.store.nodes.size], lop⟩ {}, st1) := by
  simp [Elab.elabDescWith, Instr.desc, hinner, hcell, typeUnOp, getT, hnumber, checkNum,
    bind, ReaderT.bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get,
    StateT.get, pure, ReaderT.pure, StateT.pure, Except.pure, liftM, monadLift,
    MonadLift.monadLift, one, isIntVT, isFloatVT, mismatch]
  try rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ConstWitnessNegDispatch
