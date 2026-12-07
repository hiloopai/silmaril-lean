module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.I64ElabFrame.Defs

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab
open Silmaril.Wasm.Wax.Full.Decompile.Param

theorem resolveValType_i64 (env : ModuleEnv) (loc : Loc) (s : State) :
    resolveValType loc .i64 env s = .ok (⟨.i64, none⟩, s) := by
  unfold resolveValType
  cases env.aliases.length <;> rfl

theorem elabFuncWith_i64_setup (cfg : Config) (env : ModuleEnv) (body : List (Instr Loc))
    (lf : Loc) :
    Elab.run env (elabFuncWith cfg [] [.i64] body lf none) =
      (((elabFuncWithBody cfg [.i64] body lf none #[0]).run env).run Silmaril.Wasm.Wax.Full.Decompile.Param.constI64ElabSetupState).map
        fun (a, s) => (a, s.store) := by
  rw [elabFuncWith_eq_factored]
  simp only [Elab.run, withScope]
  generalize hx : ((elabFuncWithBody cfg [.i64] body lf none #[0]).run env).run
    Silmaril.Wasm.Wax.Full.Decompile.Param.constI64ElabSetupState = x
  simp only [ReaderT.run] at hx
  simp [bind, ReaderT.bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, modify,
    modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, ReaderT.pure, StateT.pure,
    Except.pure, Except.bind, fresh, Store.make, ReaderT.run, StateT.run, ForIn.forIn, forIn,
    liftM, monadLift, MonadLift.monadLift, MonadLiftT.monadLift]
  rw [resolveValType_i64]
  simp only
  have hx' : elabFuncWithBody cfg [.i64] body lf none #[0] env Silmaril.Wasm.Wax.Full.Decompile.Param.constI64ElabSetupState = x := hx
  erw [hx']
  cases x <;> rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param
