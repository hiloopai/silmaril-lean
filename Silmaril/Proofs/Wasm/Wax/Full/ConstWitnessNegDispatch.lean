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

theorem neg_seq_single_number (cfg : Config) (s : String) (lop li : Loc)
    (hints hi : Hints) (env : ModuleEnv) (st : State)
    (ht : Literal.intType s = .number) (hholes : st.holes = []) (_hargs : st.blockArgs = #[]) :
    ∃ st', ((seqWith (elabWith cfg)
      [.mk (.unOp ⟨.neg, lop⟩ (.mk (.int s) li hi)) lop hints]
      (some (⟨.i32, none⟩, elabCheckedWith cfg))).run env).run st =
        .ok (([.mk (.unOp ⟨.neg, lop⟩
          (.mk (.int s) ⟨#[st.store.nodes.size], li⟩ hi))
          ⟨#[st.store.nodes.size], lop⟩ hints], #[st.store.nodes.size], true), st') ∧
      st'.store = { st.store with nodes := st.store.nodes.push (Node.root InferredType.number) } ∧
      st'.reachable = true := by
  let prep : State := { st with reachable := true, holes := [], blockArgs := #[] }
  let st' : State := { prep with
    store := { prep.store with nodes := prep.store.nodes.push (Node.root InferredType.number) } }
  have hj : ((elabWith cfg
      (.mk (.unOp ⟨.neg, lop⟩ (.mk (.int s) li hi)) lop hints)).run env).run prep =
      .ok (.mk (.unOp ⟨.neg, lop⟩
        (.mk (.int s) ⟨#[st.store.nodes.size], li⟩ hi))
        ⟨#[st.store.nodes.size], lop⟩ hints, st') := by
    have hinner := elab_int_number_stage cfg (elabAt cfg 99999) (elabCheckedAt cfg 99999)
      s li hi env prep ht
    have hneg := neg_dispatch_number cfg (elabAt cfg 99999) (elabCheckedAt cfg 99999)
      s lop li env prep st' (.mk (.int s) ⟨#[st.store.nodes.size], li⟩ hi) hinner
      (by simp [st', prep]) (by simp [st', prep])
    simpa [elabWith, dispatchFuel] using hneg
  have hseq := Silmaril.Wasm.Wax.Full.Decompile.Param.seqWith_single
    (elabWith cfg) (.mk (.unOp ⟨.neg, lop⟩ (.mk (.int s) li hi)) lop hints)
    (some (⟨.i32, none⟩, elabCheckedWith cfg)) env st st'
    (.mk (.unOp ⟨.neg, lop⟩
      (.mk (.int s) ⟨#[st.store.nodes.size], li⟩ hi))
      ⟨#[st.store.nodes.size], lop⟩ hints) st.store.nodes.size
    (by simp [holeEvents_eq, holeEvents.prefix, holeEvents.children, Instr.desc])
    (by rfl) (by rfl) (by rfl) (by rfl) hj
    (by rfl) (by simp [prep, st'] at hholes ⊢) (by simp [prep, st'] at _hargs ⊢)
  let final : State := { st' with locals := st.locals, holes := st.holes, blockArgs := #[],
    seqUninit := st'.uninit,
    uninit := st.uninit ++ st'.uninit.filter (· ∉ st.uninit) }
  refine ⟨final, ?_, ?_, ?_⟩
  · simpa [final, st', prep, hholes] using hseq
  · simp [final, st', prep]
  · simp [final, st', prep]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ConstWitnessNegDispatch
