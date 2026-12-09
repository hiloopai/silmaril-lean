module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeLower.ElabIntStage.Defs

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CTreeLowerElabIntStage

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Elab

theorem elab_int_number_stage (cfg : Config) (rec : Instr Loc → ElabM TypedInstr)
    (chk : IValType → Instr Loc → ElabM TypedInstr) (s : String) (loc : Loc) (hints : Hints)
    (env : ModuleEnv) (st : State) (ht : Literal.intType s = .number) :
    ((Elab.elabDescWith cfg rec chk (.mk (.int s) loc hints)).run env).run st =
      .ok (.mk (.int s) ⟨#[st.store.nodes.size], loc⟩ hints,
        { st with store := { st.store with nodes := st.store.nodes.push (Node.root InferredType.number) } }) := by
  change Except.ok (_, _) = _
  rw [ht]
  rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CTreeLowerElabIntStage
