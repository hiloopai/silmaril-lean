module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.ConstWitnessSeqSingle.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeLower.ElabIntStage.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElabEntry.Thms
import Silmaril.Proofs.Wasm.Wax.Full.ConstWitnessSeqSingle

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab

theorem seq_single_number_labels (cfg : Config) (s : String) (loc : Loc) (hints : Hints)
    (env : ModuleEnv) (st : State) (ht : Literal.intType s = .number)
    (hholes : st.holes = []) (hargs : st.blockArgs = #[]) :
    ∃ st', ((seqWith (elabWith cfg) [.mk (.int s) loc hints]
      (some (⟨.i32, none⟩, elabCheckedWith cfg))).run env).run st =
      .ok (([.mk (.int s) ⟨#[st.store.nodes.size], loc⟩ hints],
        #[st.store.nodes.size], true), st') ∧
      st'.store = { st.store with nodes := st.store.nodes.push (Node.root InferredType.number) } ∧
      st'.reachable = true ∧ st'.labels = st.labels :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ConstWitnessSeqSingle.seq_single_number_labels
    cfg s loc hints env st ht hholes hargs

end Silmaril.Wasm.Wax.Full.Decompile.Param
