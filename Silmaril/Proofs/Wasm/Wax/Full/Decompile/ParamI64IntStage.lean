module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.I64IntStage.Defs

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab

/-- This is the built-in unsigned integer literal stage. It pushes the inferred numeric root
for either `.number` or `.largeInt`. It does not choose a recursive dispatcher branch or
elaborate unary negation. -/
theorem elab_int_numeric_stage (cfg : Config) (rec : Instr Loc → ElabM TypedInstr)
    (chk : IValType → Instr Loc → ElabM TypedInstr) (s : String) (loc : Loc) (hints : Hints)
    (env : ModuleEnv) (st : State) (v : InferredType)
    (ht : Literal.intType s = v) (hv : v = .number ∨ v = .largeInt) :
    ((elabDescWith cfg rec chk (.mk (.int s) loc hints)).run env).run st =
      .ok (.mk (.int s) ⟨#[st.store.nodes.size], loc⟩ hints,
        { st with store := { st.store with nodes := st.store.nodes.push (Node.root v) } }) := by
  rcases hv with rfl | rfl <;>
    change Except.ok (_, _) = _ <;>
    rw [ht] <;>
    rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param
