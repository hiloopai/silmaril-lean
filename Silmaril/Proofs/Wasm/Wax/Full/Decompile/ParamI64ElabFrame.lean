module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.I64ElabFrame.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLitElab.Thms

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

theorem elabFuncWithBody_i64_single (cfg : Config) (env : ModuleEnv) (lf : Loc) (i : Instr Loc)
    (j : TypedInstr) (c : Cell) (s2 : State)
    (hseq : ((seqWith (elabWith cfg) [i] (some (⟨.i64, none⟩, elabCheckedWith cfg))).run env).run
      constI64ElabSeqState = .ok (([j], #[c], true), s2))
    (hj : j.info.cells = #[c])
    (ht : s2.store.get c = .number ∨ s2.store.get c = .largeInt)
    (hr : s2.store.get 0 = .valtype ⟨.i64, none⟩)
    (hl : s2.labels = constI64ElabSeqState.labels) :
    ((elabFuncWithBody cfg [.i64] [i] lf none #[0]).run env).run constI64ElabSetupState =
      .ok ([j], { { s2 with labels := [], locals := [] } with
        store := s2.store.set c (.valtype ⟨.i64, none⟩) }) := by
  have hseq' : (seqWith (elabWith cfg) [i] (some (⟨.i64, none⟩, elabCheckedWith cfg))) env
      constI64ElabSeqState = .ok (([j], #[c], true), s2) := hseq
  have hcv : (checkValues (mkHooks cfg) lf #[c] #[0]).run env
      { s2 with labels := [], locals := [] } =
      .ok ((), { { s2 with labels := [], locals := [] } with
        store := s2.store.set c (.valtype ⟨.i64, none⟩) }) := by
    rcases ht with ht | ht <;>
      simp [checkValues, checkWith, check, getT, ht, hr, setT, modify, modifyGet,
        MonadStateOf.modifyGet, StateT.modifyGet, bind, ReaderT.bind, StateT.bind,
        Except.bind, get, getThe, MonadStateOf.get, StateT.get, pure, ReaderT.pure,
        StateT.pure, Except.pure, liftM, monadLift, MonadLift.monadLift,
        MonadLiftT.monadLift, ReaderT.run]
  have hcv' : (checkValues (mkHooks cfg) lf #[c] #[0]) env { s2 with labels := [], locals := [] } =
      .ok ((), { { s2 with labels := [], locals := [] } with
        store := s2.store.set c (.valtype ⟨.i64, none⟩) }) := hcv
  have hrt : retagLastBlock [j] #[c] s2.reachable #[0] = false := by
    simp [retagLastBlock, divergentInferredBlock, hj]
  unfold elabFuncWithBody
  simp only [ReaderT.run, StateT.run, bind, ReaderT.bind, StateT.bind, Functor.map, StateT.map,
    resolveValType_i64, Option.map_none, withLabel, mkHooks, hooksOf, get, getThe,
    MonadStateOf.get, StateT.get, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure,
    Except.bind, Except.pure, liftM, monadLift, MonadLift.monadLift, MonadLiftT.monadLift]
  erw [hseq']
  simp only [hl, constI64ElabSeqState, ReaderT.pure, ReaderT.bind]
  simp only [mkHooks, hooksOf] at hcv'
  simp only [List.length_singleton]
  simp only [bind, StateT.bind, pure, StateT.pure, StateT.modifyGet, Except.pure, Except.bind,
    ↓reduceIte, hrt, Bool.false_eq_true, beq_self_eq_true,
    show (#[c] : Array Cell).size = 1 from rfl]
  rw [hl]
  simp [constI64ElabSetupState, constI64ElabSeqState, bind, ReaderT.bind, StateT.bind,
    Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure, hcv']

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param
