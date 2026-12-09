module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.I64IntStage.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamI64IntStage

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab

theorem elab_int_numeric_stage (cfg : Config) (rec : Instr Loc → ElabM TypedInstr)
    (chk : IValType → Instr Loc → ElabM TypedInstr) (s : String) (loc : Loc) (hints : Hints)
    (env : ModuleEnv) (st : State) (v : InferredType)
    (ht : Literal.intType s = v) (hv : v = .number ∨ v = .largeInt) :
    ((elabDescWith cfg rec chk (.mk (.int s) loc hints)).run env).run st =
      .ok (.mk (.int s) ⟨#[st.store.nodes.size], loc⟩ hints,
        { st with store := { st.store with nodes := st.store.nodes.push (Node.root v) } }) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.elab_int_numeric_stage cfg rec chk s loc hints env st v ht hv

end Silmaril.Wasm.Wax.Full.Decompile.Param
