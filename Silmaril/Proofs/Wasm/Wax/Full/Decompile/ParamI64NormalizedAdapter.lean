module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.I64NormalizedAdapter.Defs

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab

/-! This is the numeric fallback continuation of the production cast branch. It starts after
all registered lanes have returned `none`. The recursive operand result is supplied as `v'`
with its singleton cell and actual operand-store shape. Lane fallthrough and recursive
operand elaboration are premises of the surrounding production branch, not proved here. -/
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
            .root (.valtype ⟨.i64, none⟩)] } }) := by
  simp only [one, hcell, pure, ReaderT.pure, StateT.pure, Except.pure,
    ReaderT.run, StateT.run, ReaderT.bind, StateT.bind, bind]
  simp [Except.bind]
  have hd : typeConversion loc 1 (.ascribed .i64) env s =
      .ok (2, { s with store := { s.store with nodes :=
        #[.root (.valtype ⟨.i64, none⟩), .root (.valtype ⟨.i64, none⟩),
          .root (.valtype ⟨.i64, none⟩)] } }) := by
    have hw := Silmaril.Wasm.Wax.Full.Decompile.Param.typeConversion_i64_after_one
      env s v' loc hcell v hv hstore
    simpa only [one, hcell, pure, ReaderT.pure, StateT.pure, Except.pure,
      ReaderT.run, StateT.run, ReaderT.bind, StateT.bind, bind, Except.bind] using hw
  rw [hd]
  rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param
