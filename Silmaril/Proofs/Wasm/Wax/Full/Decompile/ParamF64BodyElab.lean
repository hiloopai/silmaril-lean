module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.F64BodyElab.Defs

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.F64BodyElab

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.F64BodyElab

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

theorem resolveValType_f64 (env : ModuleEnv) (loc : Loc) (s : State) :
    resolveValType loc .f64 env s = .ok (⟨.f64, none⟩, s) := by
  unfold resolveValType
  cases env.aliases.length <;> rfl

theorem elabFuncWithBody_f64_single (cfg : Config) (env : ModuleEnv) (lf : Loc) (i : Instr Loc)
    (j : TypedInstr) (s2 : State)
    (hseq : ((seqWith (elabWith cfg) [i] (some (⟨.f64, none⟩, elabCheckedWith cfg))).run env).run
      f64ElabSeqState = .ok (([j], #[1], true), s2))
    (hj : j.info.cells = #[1]) (hs : s2.store = f64BodyStore)
    (hl : s2.labels = f64ElabSeqState.labels) :
    ((elabFuncWithBody cfg [.f64] [i] lf none #[0]).run env).run f64ElabSetupState =
      .ok ([j], { s2 with labels := [], locals := [], store := f64ResultStore }) := by
  have hseq' : (seqWith (elabWith cfg) [i] (some (⟨.f64, none⟩, elabCheckedWith cfg))) env
      f64ElabSeqState = .ok (([j], #[1], true), s2) := hseq
  have hcv := F64LitElab.checkValues_float_to_f64 cfg env lf
    { s2 with labels := [], locals := [] } .float hs (by simp)
  have hcv' : (checkValues (mkHooks cfg) lf #[1] #[0]) env
      { s2 with labels := [], locals := [] } =
      .ok ((), { { s2 with labels := [], locals := [] } with store := f64ResultStore }) := hcv
  have hrt : retagLastBlock [j] #[1] s2.reachable #[0] = false := by
    simp [retagLastBlock, divergentInferredBlock, hj]
  unfold elabFuncWithBody
  simp only [ReaderT.run, StateT.run, bind, ReaderT.bind, StateT.bind, Functor.map, StateT.map,
    resolveValType_f64, Option.map_none, withLabel, mkHooks, hooksOf, get, getThe,
    MonadStateOf.get, StateT.get, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
    pure, Except.bind, Except.pure, liftM, monadLift, MonadLift.monadLift, MonadLiftT.monadLift]
  erw [hseq']
  simp only [hl, f64ElabSeqState, ReaderT.pure, ReaderT.bind]
  simp only [mkHooks, hooksOf] at hcv'
  simp only [List.length_singleton]
  simp only [bind, StateT.bind, pure, StateT.pure, StateT.modifyGet, Except.pure, Except.bind,
    ↓reduceIte, hrt, Bool.false_eq_true, show (#[1] : Array Cell).size = 1 from rfl,
    beq_self_eq_true, ReaderT.bind]
  rw [hl]
  erw [hcv']
  rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.F64BodyElab
