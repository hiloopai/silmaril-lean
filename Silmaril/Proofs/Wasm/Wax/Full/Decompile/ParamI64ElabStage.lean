module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.I64ElabStage.Defs

set_option linter.unusedSimpArgs false

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab

theorem typeConversion_i64_root (env : ModuleEnv) (s : State) (v : InferredType)
    (loc : Loc) (hstore : s.store = { nodes := #[.root (.valtype ⟨.i64, none⟩), .root v] })
    (hv : v = .number ∨ v = .largeInt) :
    ((typeConversion loc 1 (.ascribed .i64)).run env).run s =
      .ok (2, { s with store := { s.store with nodes :=
        #[.root (.valtype ⟨.i64, none⟩), .root (.valtype ⟨.i64, none⟩),
          .root (.valtype ⟨.i64, none⟩)] } }) := by
  cases s with
  | mk store locals labels returns reachable uninit holes blockArgs seqUninit replayed unfilled =>
    change store = { nodes := #[.root (.valtype ⟨.i64, none⟩), .root v] } at hstore
    subst store
    rcases hv with rfl | rfl <;>
      simp [typeConversion, resolveValType, check, getT, setT, fresh, Store.set, Store.find,
        Store.make, Store.find.go, bind, ReaderT.bind, StateT.bind, Except.bind, get, getThe,
        MonadStateOf.get, StateT.get, pure, ReaderT.pure, StateT.pure, Except.pure,
        modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet] <;>
      cases env.aliases.length <;> rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param
