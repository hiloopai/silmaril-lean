module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatSingleton.Defs

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FloatAscription

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab

set_option linter.unusedSimpArgs false

theorem typeConversion_f32_root (env : ModuleEnv) (s : State) (v : InferredType)
    (loc : Loc) (hstore : s.store = { nodes := #[.root (.valtype ⟨.f32, none⟩), .root v] })
    (hv : v = .float) :
    ((typeConversion loc 1 (.ascribed .f32)).run env).run s =
      .ok (2, { s with store := { s.store with nodes :=
        #[.root (.valtype ⟨.f32, none⟩), .root (.valtype ⟨.f32, none⟩),
          .root (.valtype ⟨.f32, none⟩)] } }) := by
  cases s with
  | mk store locals labels returns reachable uninit holes blockArgs seqUninit replayed unfilled =>
    change store = { nodes := #[.root (.valtype ⟨.f32, none⟩), .root v] } at hstore
    subst store
    subst v
    simp [typeConversion, resolveValType, check, getT, setT, fresh, Store.set, Store.make,
      Store.find, Store.find.go, bind, ReaderT.bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, pure, ReaderT.pure, StateT.pure, Except.bind,
      Except.pure, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]
    cases env.aliases.length <;> rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FloatAscription
