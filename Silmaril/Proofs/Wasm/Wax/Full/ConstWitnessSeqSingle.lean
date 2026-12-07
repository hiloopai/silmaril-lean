module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeLower.ElabIntStage.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElabEntry.Thms

set_option linter.unusedSimpArgs false

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ConstWitnessSeqSingle

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Elab
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeLower

theorem elabAt_number_step (cfg : Config) (s : String) (loc : Loc) (hints : Hints)
    (n : Nat) (env : ModuleEnv) (st : State) (ht : Literal.intType s = .number) :
    ((elabAt cfg (n + 1) (.mk (.int s) loc hints)).run env).run st =
      .ok (.mk (.int s) ⟨#[st.store.nodes.size], loc⟩ hints,
        { st with store := { st.store with nodes := st.store.nodes.push (Node.root InferredType.number) } }) := by
  rw [elabAt]
  exact elab_int_number_stage cfg (elabAt cfg n) (elabCheckedAt cfg n) s loc hints env st ht

theorem seq_single_number (cfg : Config) (s : String) (loc : Loc) (hints : Hints)
    (env : ModuleEnv) (st : State) (ht : Literal.intType s = .number)
    (hholes : st.holes = []) (_hargs : st.blockArgs = #[]) :
    ∃ st', ((seqWith (elabWith cfg) [.mk (.int s) loc hints]
      (some (⟨.i32, none⟩, elabCheckedWith cfg))).run env).run st =
      .ok (([.mk (.int s) ⟨#[st.store.nodes.size], loc⟩ hints],
        #[st.store.nodes.size], true), st') ∧
      st'.store = { st.store with nodes := st.store.nodes.push (Node.root InferredType.number) } ∧
      st'.reachable = true := by
  let prep : State := { st with reachable := true, holes := [], blockArgs := #[] }
  let st' : State := { prep with store := { prep.store with nodes := prep.store.nodes.push (Node.root InferredType.number) } }
  have hj : ((elabWith cfg (.mk (.int s) loc hints)).run env).run prep =
      .ok (.mk (.int s) ⟨#[st.store.nodes.size], loc⟩ hints, st') := by
    simpa [elabWith, dispatchFuel, prep, st'] using
      (elabAt_number_step cfg s loc hints 99999 env prep ht)
  have hseq := Silmaril.Wasm.Wax.Full.Decompile.Param.seqWith_single
    (elabWith cfg) (.mk (.int s) loc hints)
    (some (⟨.i32, none⟩, elabCheckedWith cfg)) env st st'
    (.mk (.int s) ⟨#[st.store.nodes.size], loc⟩ hints) st.store.nodes.size
    (by simp [holeEvents_eq, holeEvents.prefix, holeEvents.children, Instr.desc]) (by rfl) (by rfl) (by rfl) (by rfl) hj
    (by rfl) (by simp [prep, st'] at hholes ⊢) (by simp [prep, st'] at _hargs ⊢)
  let final : State := { st' with locals := st.locals, holes := st.holes, blockArgs := #[], seqUninit := st'.uninit, uninit := st.uninit ++ st'.uninit.filter (· ∉ st.uninit) }
  refine ⟨final, ?_, ?_, ?_⟩
  · simpa [final, st', prep, hholes] using hseq
  · simp [final, st', prep]
  · simp [final, st', prep]

theorem seq_single_number_labels (cfg : Config) (s : String) (loc : Loc) (hints : Hints)
    (env : ModuleEnv) (st : State) (ht : Literal.intType s = .number)
    (hholes : st.holes = []) (_hargs : st.blockArgs = #[]) :
    ∃ st', ((seqWith (elabWith cfg) [.mk (.int s) loc hints]
      (some (⟨.i32, none⟩, elabCheckedWith cfg))).run env).run st =
      .ok (([.mk (.int s) ⟨#[st.store.nodes.size], loc⟩ hints],
        #[st.store.nodes.size], true), st') ∧
      st'.store = { st.store with nodes := st.store.nodes.push (Node.root InferredType.number) } ∧
      st'.reachable = true ∧ st'.labels = st.labels := by
  let prep : State := { st with reachable := true, holes := [], blockArgs := #[] }
  let st' : State := { prep with store := { prep.store with nodes := prep.store.nodes.push (Node.root InferredType.number) } }
  have hj : ((elabWith cfg (.mk (.int s) loc hints)).run env).run prep =
      .ok (.mk (.int s) ⟨#[st.store.nodes.size], loc⟩ hints, st') := by
    simpa [elabWith, dispatchFuel, prep, st'] using
      (elabAt_number_step cfg s loc hints 99999 env prep ht)
  have hseq := Silmaril.Wasm.Wax.Full.Decompile.Param.seqWith_single
    (elabWith cfg) (.mk (.int s) loc hints)
    (some (⟨.i32, none⟩, elabCheckedWith cfg)) env st st'
    (.mk (.int s) ⟨#[st.store.nodes.size], loc⟩ hints) st.store.nodes.size
    (by simp [holeEvents_eq, holeEvents.prefix, holeEvents.children, Instr.desc])
    (by rfl) (by rfl) (by rfl) (by rfl) hj
    (by rfl) (by simp [prep, st'] at hholes ⊢) (by simp [prep, st'] at _hargs ⊢)
  let final : State := { st' with locals := st.locals, holes := st.holes, blockArgs := #[], seqUninit := st'.uninit, uninit := st.uninit ++ st'.uninit.filter (· ∉ st.uninit) }
  refine ⟨final, ?_, ?_, ?_, ?_⟩
  · simpa [final, st', prep, hholes] using hseq
  · simp [final, st', prep]
  · simp [final, st', prep]
  · simp [final, st', prep]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ConstWitnessSeqSingle
