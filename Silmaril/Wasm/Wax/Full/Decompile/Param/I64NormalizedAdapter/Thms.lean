module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.I64NormalizedAdapter.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamI64NormalizedAdapter

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab

theorem i64CastNumericContinuation (env : ModuleEnv) (s : State)
    (v' : TypedInstr) (loc : Loc) (v : InferredType)
    (hcell : v'.info.cells = #[1]) (hv : v = .number ∨ v = .largeInt)
    (hstore : s.store = { nodes := #[.root (.valtype ⟨.i64, none⟩), .root v] }) :
    ((do
      let c ← typeConversion loc (← one v') (.ascribed .i64)
      pure (Instr.mk (.cast v' (.ascribed .i64)) (annot #[c] loc) {})).run env).run s =
      .ok (Instr.mk (.cast v' (.ascribed .i64)) ⟨#[2], loc⟩ {},
        { s with store := { s.store with nodes :=
          #[.root (.valtype ⟨.i64, none⟩), .root (.valtype ⟨.i64, none⟩),
            .root (.valtype ⟨.i64, none⟩)] } }) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.i64CastNumericContinuation env s v' loc v hcell hv hstore

end Silmaril.Wasm.Wax.Full.Decompile.Param
