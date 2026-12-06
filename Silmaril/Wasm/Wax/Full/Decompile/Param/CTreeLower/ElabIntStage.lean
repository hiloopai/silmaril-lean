module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.Module.Defs

@[expose] public section

/-! # Singleton nonnegative integer elaboration

This isolates the production integer constructor dispatch before sequence framing and final
result checking. The premise identifies the numeric-literal lattice result as `.number`.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeLower

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Elab

/-- An i32-compatible nonnegative integer dispatch allocates one exact numeric cell. -/
theorem elab_int_number_stage (cfg : Config) (rec : Instr Loc → ElabM TypedInstr)
    (chk : IValType → Instr Loc → ElabM TypedInstr) (s : String) (loc : Loc) (hints : Hints)
    (env : ModuleEnv) (st : State) (ht : Literal.intType s = .number) :
    ((Elab.elabDescWith cfg rec chk (.mk (.int s) loc hints)).run env).run st =
      .ok (.mk (.int s) ⟨#[st.store.nodes.size], loc⟩ hints,
        { st with store := { st.store with nodes := st.store.nodes.push (Node.root InferredType.number) } }) := by
  change Except.ok (_, _) = _
  rw [ht]
  rfl

end Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeLower
