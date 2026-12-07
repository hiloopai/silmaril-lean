module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.ConstElabFrame.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatCompile.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatSingleton.Defs

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FloatSingleton

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Elab
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.FloatSingleton

theorem checkValues_float_to_f32 (cfg : Config) (env : ModuleEnv) (loc : Loc) (s : State)
    (hs : s.store = { nodes := #[.root (.valtype ⟨.f32, none⟩), .root .float] }) :
    ((checkValues (mkHooks cfg) loc #[1] #[0]).run env).run s =
      .ok ((), { s with store :=
        { nodes := #[.root (.valtype ⟨.f32, none⟩), .root (.valtype ⟨.f32, none⟩)] } }) := by
  cases s with
  | mk store locals labels returns reachable uninit holes blockArgs seqUninit replayed unfilled =>
    cases hs
    rfl

theorem resolveValType_f32 (env : ModuleEnv) (loc : Loc) (s : State) :
    resolveValType loc .f32 env s = .ok (⟨.f32, none⟩, s) := by
  unfold resolveValType
  cases env.aliases.length <;> rfl

theorem elabFuncWith_f32_setup (cfg : Config) (env : ModuleEnv) (body : List (Instr Loc))
    (lf : Loc) :
    Elab.run env (elabFuncWith cfg [] [.f32] body lf none) =
      (((elabFuncWithBody cfg [.f32] body lf none #[0]).run env).run floatElabSetupState).map
        fun (a, s) => (a, s.store) := by
  rw [elabFuncWith_eq_factored]
  simp only [Elab.run, withScope]
  generalize hx : ((elabFuncWithBody cfg [.f32] body lf none #[0]).run env).run
    floatElabSetupState = x
  simp only [ReaderT.run] at hx
  simp [bind, ReaderT.bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, modify,
    modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, ReaderT.pure, StateT.pure,
    Except.pure, Except.bind, fresh, Store.make, ReaderT.run, StateT.run, ForIn.forIn, forIn,
    liftM, monadLift, MonadLift.monadLift, MonadLiftT.monadLift]
  rw [resolveValType_f32]
  simp only
  have hx' : elabFuncWithBody cfg [.f32] body lf none #[0] env floatElabSetupState = x := hx
  erw [hx']
  cases x <;> rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FloatSingleton
