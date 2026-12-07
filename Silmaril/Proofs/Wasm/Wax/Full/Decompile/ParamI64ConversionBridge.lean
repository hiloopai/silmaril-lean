module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.I64ConversionBridge.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.I64ElabStage.Thms

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab

/-- A typed singleton operand in the production `.number` cell shape reaches the concrete
numeric i64 conversion result. The surrounding state and conversion location remain explicit. -/
theorem typeConversion_i64_number_after_one (env : ModuleEnv) (s : State)
    (v' : TypedInstr) (loc : Loc)
    (hcell : v'.info.cells = #[1])
    (hstore : s.store = { nodes := #[.root (.valtype ⟨.i64, none⟩), .root .number] }) :
    ((do
      let c ← typeConversion loc (← one v') (.ascribed .i64)
      pure c).run env).run s =
      .ok (2, { s with store := { s.store with nodes :=
        #[.root (.valtype ⟨.i64, none⟩), .root (.valtype ⟨.i64, none⟩),
          .root (.valtype ⟨.i64, none⟩)] } }) := by
  simp only [one, hcell, pure, ReaderT.pure, StateT.pure, Except.pure,
    ReaderT.run, StateT.run, ReaderT.bind, StateT.bind, bind]
  simp [Except.bind]
  change ((typeConversion loc 1 (.ascribed .i64)).run env).run s = _
  exact Silmaril.Wasm.Wax.Full.Decompile.Param.typeConversion_i64_root env s .number loc hstore (Or.inl rfl)

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param
