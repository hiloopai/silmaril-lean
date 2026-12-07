module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.I64NormalizedAdapter.Defs

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab

/-- The production numeric continuation in its elaborated environment/state form. -/
theorem normalized_i64_continuation (env : ModuleEnv) (s : State)
    (v' : TypedInstr) (loc : Loc) (v : InferredType)
    (hcell : v'.info.cells = #[1]) (hv : v = .number ∨ v = .largeInt)
    (hstore : s.store = { nodes := #[.root (.valtype ⟨.i64, none⟩), .root v] }) :
    (ReaderT.run (do
      let c ← typeConversion loc (← one v') (.ascribed .i64)
      pure c) env).run s =
      .ok (2, { s with store := { s.store with nodes :=
        #[.root (.valtype ⟨.i64, none⟩), .root (.valtype ⟨.i64, none⟩),
          .root (.valtype ⟨.i64, none⟩)] } }) := by
  simpa only [ReaderT.run, StateT.run, ReaderT.bind, StateT.bind, bind] using
    (Silmaril.Wasm.Wax.Full.Decompile.Param.typeConversion_i64_after_one env s v' loc hcell v hv hstore)

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param
