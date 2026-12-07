module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.ConstWitnessNegDispatch.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Literal.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElabEntry.Thms
import Silmaril.Proofs.Wasm.Wax.Full.ConstWitnessNegDispatch

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab

theorem neg_intLit_seq_single (cfg : Config) (b : BitVec 32) (lo lop li : Loc)
    (hints hi : Hints) (env : ModuleEnv) (st : State) (hneg : b.toInt < 0)
    (hholes : st.holes = []) (hargs : st.blockArgs = #[]) :
    ∃ st', ((seqWith (elabWith cfg)
      [.mk (.unOp ⟨.neg, lop⟩ (.mk (.int (toString (-b.toInt).toNat)) li hi)) lo hints]
      (some (⟨.i32, none⟩, elabCheckedWith cfg))).run env).run st =
        .ok (([.mk (.unOp ⟨.neg, lop⟩
          (.mk (.int (toString (-b.toInt).toNat)) ⟨#[st.store.nodes.size], li⟩ hi))
          ⟨#[st.store.nodes.size], lo⟩ hints], #[st.store.nodes.size], true), st') ∧
      st'.store = { st.store with nodes := st.store.nodes.push (Node.root InferredType.number) } ∧
      st'.reachable = true ∧ st'.labels = st.labels :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ConstWitnessNegDispatch.neg_intLit_seq_single
    cfg b lo lop li hints hi env st hneg hholes hargs

end Silmaril.Wasm.Wax.Full.Decompile.Param
