module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeLower.ElabIntStage.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Literal.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamCTreeLowerElabIntStage

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeLower

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Elab

/-- An integer literal classified as `.number` allocates one exact numeric cell. -/
theorem elab_int_number_stage (cfg : Config) (rec : Instr Loc → ElabM TypedInstr)
    (chk : IValType → Instr Loc → ElabM TypedInstr) (s : String) (loc : Loc) (hints : Hints)
    (env : ModuleEnv) (st : State) (ht : Literal.intType s = .number) :
    ((Elab.elabDescWith cfg rec chk (.mk (.int s) loc hints)).run env).run st =
      .ok (.mk (.int s) ⟨#[st.store.nodes.size], loc⟩ hints,
        { st with store := { st.store with nodes := st.store.nodes.push (Node.root InferredType.number) } }) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CTreeLowerElabIntStage.elab_int_number_stage
    cfg rec chk s loc hints env st ht

end Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeLower
