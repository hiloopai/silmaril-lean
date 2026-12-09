module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.ConstElabFrame.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeLower.ElabFinalI32Cell.Thms

@[expose] public section

/-! # Proofs: the elaboration frame of a function `() → i32` -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Decompile.Param

theorem resolveValType_i32 (env : ModuleEnv) (loc : Loc) (s : State) :
    resolveValType loc .i32 env s = .ok (⟨.i32, none⟩, s) := by
  unfold resolveValType
  cases env.aliases.length <;> rfl

theorem elabFuncWith_i32_setup (cfg : Config) (env : ModuleEnv) (body : List (Instr Loc))
    (lf : Loc) :
    Elab.run env (elabFuncWith cfg [] [.i32] body lf none) =
      (((elabFuncWithBody cfg [.i32] body lf none #[0]).run env).run constElabSetupState).map
        fun (a, s) => (a, s.store) := by
  rw [elabFuncWith_eq_factored]
  simp only [Elab.run, withScope]
  generalize hx : ((elabFuncWithBody cfg [.i32] body lf none #[0]).run env).run
    constElabSetupState = x
  simp only [ReaderT.run] at hx
  simp [bind, ReaderT.bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, modify,
    modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, ReaderT.pure, StateT.pure,
    Except.pure, Except.bind, fresh, Store.make, ReaderT.run, StateT.run, ForIn.forIn, forIn, liftM,
    monadLift, MonadLift.monadLift, MonadLiftT.monadLift]
  rw [resolveValType_i32]
  simp only
  have hx' : elabFuncWithBody cfg [.i32] body lf none #[0] env constElabSetupState = x := hx
  erw [hx']
  cases x <;> rfl

theorem elabFuncWithBody_i32_single (cfg : Config) (env : ModuleEnv) (lf : Loc) (i : Instr Loc)
    (j : TypedInstr) (s2 : State)
    (hseq : ((seqWith (elabWith cfg) [i] (some (⟨.i32, none⟩, elabCheckedWith cfg))).run env).run
      constElabSeqState = .ok (([j], #[1], true), s2))
    (hj : j.info.cells = #[1]) (hs : s2.store = constNumberStore)
    (hl : s2.labels = constElabSeqState.labels) :
    ((elabFuncWithBody cfg [.i32] [i] lf none #[0]).run env).run constElabSetupState =
      .ok ([j], { s2 with labels := [], locals := [], store := constI32Store }) := by
  have hseq' : (seqWith (elabWith cfg) [i] (some (⟨.i32, none⟩, elabCheckedWith cfg))) env
      constElabSeqState = .ok (([j], #[1], true), s2) := hseq
  have hcv := Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeLower.checkValues_number_to_i32 cfg env lf
    { s2 with labels := [], locals := [] } hs
  have hcv' : (checkValues (mkHooks cfg) lf #[1] #[0]) env { s2 with labels := [], locals := [] } =
      .ok ((), { { s2 with labels := [], locals := [] } with store := constI32Store }) := hcv
  have hrt : retagLastBlock [j] #[1] s2.reachable #[0] = false := by
    simp [retagLastBlock, divergentInferredBlock, hj]
  unfold elabFuncWithBody
  simp only [ReaderT.run, StateT.run, bind, ReaderT.bind, StateT.bind, Functor.map, StateT.map,
    resolveValType_i32, Option.map_none, withLabel, mkHooks, hooksOf, get, getThe,
    MonadStateOf.get, StateT.get, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure,
    Except.bind, Except.pure, liftM, monadLift, MonadLift.monadLift, MonadLiftT.monadLift]
  erw [hseq']
  simp only [hl, constElabSeqState, ReaderT.pure, ReaderT.bind]
  simp only [mkHooks, hooksOf] at hcv'
  simp only [List.length_singleton]
  simp only [bind, StateT.bind, pure, StateT.pure, StateT.modifyGet, Except.pure, Except.bind,
    ↓reduceIte, hrt, Bool.false_eq_true, show (#[1] : Array Cell).size = 1 from rfl,
    beq_self_eq_true, ReaderT.bind]
  rw [hl]
  erw [hcv']
  rfl

theorem elabFuncWith_i32_single (cfg : Config) (env : ModuleEnv) (lf : Loc) (i : Instr Loc)
    (j : TypedInstr) (s2 : State)
    (hseq : ((seqWith (elabWith cfg) [i] (some (⟨.i32, none⟩, elabCheckedWith cfg))).run env).run
      constElabSeqState = .ok (([j], #[1], true), s2))
    (hj : j.info.cells = #[1]) (hs : s2.store = constNumberStore)
    (hl : s2.labels = constElabSeqState.labels) :
    Elab.run env (elabFuncWith cfg [] [.i32] [i] lf none) = .ok ([j], constI32Store) := by
  rw [elabFuncWith_i32_setup, elabFuncWithBody_i32_single cfg env lf i j s2 hseq hj hs hl]
  rfl

theorem valType_constI32Store (info : TypeInfo) (i : TypedInstr) (hi : i.info.cells = #[1]) :
    Typing.valType? ⟨constI32Store, info⟩ i = some .i32 := by
  unfold Typing.valType? Typing.types
  rw [hi]
  have := Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeLower.refined_i32_cell_get
  simp [constI32Store, this, InferredType.default?, Typing.unpack]

theorem constElabSeqState_store_push :
    ({ constElabSeqState.store with
        nodes := constElabSeqState.store.nodes.push (Node.root InferredType.number) } : Store) =
      constNumberStore := rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param
