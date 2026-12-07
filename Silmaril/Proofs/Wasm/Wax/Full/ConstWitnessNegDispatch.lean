module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeLower.ElabIntStage.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElabEntry.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElab.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Literal.Thms

set_option linter.unusedSimpArgs false

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ConstWitnessNegDispatch

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Elab
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeLower

theorem neg_dispatch_number
    (cfg : Config) (rec : Instr Loc → ElabM TypedInstr)
    (chk : IValType → Instr Loc → ElabM TypedInstr)
    (s : String) (lo lop li : Loc) (hints hi : Hints) (env : ModuleEnv)
    (st st1 : State) (inner : TypedInstr)
    (hinner : (rec (.mk (.int s) li hi) env st) = .ok (inner, st1))
    (hcell : inner.info.cells = #[st.store.nodes.size])
    (hnumber : st1.store.get st.store.nodes.size = .number) :
    (Elab.elabDescWith cfg rec chk
      (.mk (.unOp ⟨.neg, lop⟩ (.mk (.int s) li hi)) lo hints) env st) =
      .ok (.mk (.unOp ⟨.neg, lop⟩ inner) ⟨#[st.store.nodes.size], lo⟩ hints, st1) := by
  cases inner with
  | mk d a h =>
  change a.cells = #[st.store.nodes.size] at hcell
  have hcells : a.cells.toList = [st.store.nodes.size] := by
    rw [hcell]
  simp [Elab.elabDescWith, Instr.desc, hinner, hcell, typeUnOp, getT, hnumber, checkNum,
    bind, ReaderT.bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get,
    StateT.get, pure, ReaderT.pure, StateT.pure, Except.pure, liftM, monadLift,
    MonadLift.monadLift, one, isIntVT, isFloatVT, mismatch, annot, Instr.info, Instr.hints]

theorem neg_seq_single_number (cfg : Config) (s : String) (lo lop li : Loc)
    (hints hi : Hints) (env : ModuleEnv) (st : State)
    (ht : Literal.intType s = .number) (hholes : st.holes = []) (_hargs : st.blockArgs = #[]) :
    ∃ st', ((seqWith (elabWith cfg)
      [.mk (.unOp ⟨.neg, lop⟩ (.mk (.int s) li hi)) lo hints]
      (some (⟨.i32, none⟩, elabCheckedWith cfg))).run env).run st =
        .ok (([.mk (.unOp ⟨.neg, lop⟩
          (.mk (.int s) ⟨#[st.store.nodes.size], li⟩ hi))
          ⟨#[st.store.nodes.size], lo⟩ hints], #[st.store.nodes.size], true), st') ∧
      st'.store = { st.store with nodes := st.store.nodes.push (Node.root InferredType.number) } ∧
      st'.reachable = true ∧ st'.labels = st.labels := by
  let prep : State := { st with reachable := true, holes := [], blockArgs := #[] }
  let st' : State := { prep with
    store := { prep.store with nodes := prep.store.nodes.push (Node.root InferredType.number) } }
  have hj : ((elabWith cfg
      (.mk (.unOp ⟨.neg, lop⟩ (.mk (.int s) li hi)) lo hints)).run env).run prep =
      .ok (.mk (.unOp ⟨.neg, lop⟩
        (.mk (.int s) ⟨#[st.store.nodes.size], li⟩ hi))
        ⟨#[st.store.nodes.size], lo⟩ hints, st') := by
    have hinner := elab_int_number_stage cfg (elabAt cfg 99998) (elabCheckedAt cfg 99998)
      s li hi env prep ht
    have hinner' : (elabAt cfg (99998 + 1) (.mk (.int s) li hi)).run env prep =
        .ok (.mk (.int s) ⟨#[st.store.nodes.size], li⟩ hi, st') := by
      rw [elabAt]
      exact hinner
    have hneg := neg_dispatch_number cfg (elabAt cfg (99998 + 1)) (elabCheckedAt cfg (99998 + 1))
      s lo lop li hints hi env prep st' (.mk (.int s) ⟨#[st.store.nodes.size], li⟩ hi) hinner'
      (by rfl) (by
        change (prep.store.make InferredType.number).2.get
          (prep.store.make InferredType.number).1 = InferredType.number
        exact Silmaril.Wasm.Wax.Full.Decompile.Param.get_make_new prep.store InferredType.number)
    rw [elabWith, dispatchFuel]
    exact hneg
  have hseq := Silmaril.Wasm.Wax.Full.Decompile.Param.seqWith_single
    (elabWith cfg) (.mk (.unOp ⟨.neg, lop⟩ (.mk (.int s) li hi)) lo hints)
    (some (⟨.i32, none⟩, elabCheckedWith cfg)) env st st'
    (.mk (.unOp ⟨.neg, lop⟩
      (.mk (.int s) ⟨#[st.store.nodes.size], li⟩ hi))
      ⟨#[st.store.nodes.size], lo⟩ hints) st.store.nodes.size
    (by simp [holeEvents_eq, holeEvents.prefix, holeEvents.children, Instr.desc])
    (by rfl) (by rfl) (by rfl) (by rfl) hj
    (by rfl) (by simp [prep, st'] at hholes ⊢) (by simp [prep, st'] at _hargs ⊢)
  let final : State := { st' with locals := st.locals, holes := st.holes, blockArgs := #[], seqUninit := st'.uninit, uninit := st.uninit ++ st'.uninit.filter (· ∉ st.uninit) }
  refine ⟨final, ?_, ?_, ?_, ?_⟩
  · simpa [final, st', prep, hholes] using hseq
  · simp [final, st', prep]
  · simp [final, st', prep]
  · simp [final, st', prep]

theorem neg_intLit_seq_single (cfg : Config) (b : BitVec 32) (lo lop li : Loc)
    (hints hi : Hints) (env : ModuleEnv) (st : State) (hneg : b.toInt < 0)
    (hholes : st.holes = []) (hargs : st.blockArgs = #[]) :
    ∃ st', ((seqWith (elabWith cfg)
      [.mk (.unOp ⟨.neg, lop⟩
        (.mk (.int (toString (-b.toInt).toNat)) li hi)) lo hints]
      (some (⟨.i32, none⟩, elabCheckedWith cfg))).run env).run st =
        .ok (([.mk (.unOp ⟨.neg, lop⟩
          (.mk (.int (toString (-b.toInt).toNat))
            ⟨#[st.store.nodes.size], li⟩ hi))
          ⟨#[st.store.nodes.size], lo⟩ hints], #[st.store.nodes.size], true), st') ∧
      st'.store = { st.store with nodes := st.store.nodes.push (Node.root InferredType.number) } ∧
      st'.reachable = true ∧ st'.labels = st.labels := by
  apply neg_seq_single_number cfg (toString (-b.toInt).toNat) lo lop li hints hi env st
  · apply Silmaril.Wasm.Wax.Full.Decompile.Literal.intType_toString_of_le_i32
    have hb := BitVec.le_toInt (x := b)
    omega
  · exact hholes
  · exact hargs

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ConstWitnessNegDispatch
