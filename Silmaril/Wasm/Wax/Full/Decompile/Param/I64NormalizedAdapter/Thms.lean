module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.I64NormalizedAdapter.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamI64NormalizedAdapter

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab

theorem normalized_i64_continuation (env : ModuleEnv) (s : State)
    (v' : TypedInstr) (loc : Loc) (v : InferredType)
    (hcell : v'.info.cells = #[1]) (hv : v = .number ∨ v = .largeInt)
    (hstore : s.store = { nodes := #[.root (.valtype ⟨.i64, none⟩), .root v] }) :
    (ReaderT.run (do
      let c ← typeConversion loc (← one v') (.ascribed .i64)
      pure c) env).run s =
      .ok (2, { s with store := { s.store with nodes :=
        #[.root (.valtype ⟨.i64, none⟩), .root (.valtype ⟨.i64, none⟩),
          .root (.valtype ⟨.i64, none⟩)] } }) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.normalized_i64_continuation env s v' loc v hcell hv hstore

end Silmaril.Wasm.Wax.Full.Decompile.Param
