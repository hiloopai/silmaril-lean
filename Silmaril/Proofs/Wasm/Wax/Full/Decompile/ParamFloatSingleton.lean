module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.ConstElabFrame.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatCompile.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatSingleton.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElabEntry.Thms

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FloatSingleton

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Elab
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.FloatSingleton

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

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

theorem elabFuncWithBody_f32_single (cfg : Config) (env : ModuleEnv) (lf : Loc) (i : Instr Loc)
    (j : TypedInstr) (s2 : State)
    (hseq : ((seqWith (elabWith cfg) [i] (some (⟨.f32, none⟩, elabCheckedWith cfg))).run env).run
      floatElabSeqState = .ok (([j], #[1], true), s2))
    (hj : j.info.cells = #[1]) (hs : s2.store = floatNumberStore)
    (hl : s2.labels = floatElabSeqState.labels) :
    ((elabFuncWithBody cfg [.f32] [i] lf none #[0]).run env).run floatElabSetupState =
      .ok ([j], { s2 with labels := [], locals := [], store := floatF32Store }) := by
  have hseq' : (seqWith (elabWith cfg) [i] (some (⟨.f32, none⟩, elabCheckedWith cfg))) env
      floatElabSeqState = .ok (([j], #[1], true), s2) := hseq
  have hcv := checkValues_float_to_f32 cfg env lf { s2 with labels := [], locals := [] } hs
  have hcv' : (checkValues (mkHooks cfg) lf #[1] #[0]) env
      { s2 with labels := [], locals := [] } =
      .ok ((), { { s2 with labels := [], locals := [] } with store := floatF32Store }) := hcv
  have hrt : retagLastBlock [j] #[1] s2.reachable #[0] = false := by
    simp [retagLastBlock, divergentInferredBlock, hj]
  unfold elabFuncWithBody
  simp only [ReaderT.run, StateT.run, bind, ReaderT.bind, StateT.bind, Functor.map, StateT.map,
    resolveValType_f32, Option.map_none, withLabel, mkHooks, hooksOf, get, getThe,
    MonadStateOf.get, StateT.get, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
    pure, Except.bind, Except.pure, liftM, monadLift, MonadLift.monadLift, MonadLiftT.monadLift]
  erw [hseq']
  simp only [hl, floatElabSeqState, ReaderT.pure, ReaderT.bind]
  simp only [mkHooks, hooksOf] at hcv'
  simp only [List.length_singleton]
  simp only [bind, StateT.bind, pure, StateT.pure, StateT.modifyGet, Except.pure, Except.bind,
    ↓reduceIte, hrt, Bool.false_eq_true, show (#[1] : Array Cell).size = 1 from rfl,
    beq_self_eq_true, ReaderT.bind]
  rw [hl]
  erw [hcv']
  rfl

theorem elabFuncWith_f32_single (cfg : Config) (env : ModuleEnv) (lf : Loc) (i : Instr Loc)
    (j : TypedInstr) (s2 : State)
    (hseq : ((seqWith (elabWith cfg) [i] (some (⟨.f32, none⟩, elabCheckedWith cfg))).run env).run
      floatElabSeqState = .ok (([j], #[1], true), s2))
    (hj : j.info.cells = #[1]) (hs : s2.store = floatNumberStore)
    (hl : s2.labels = floatElabSeqState.labels) :
    Elab.run env (elabFuncWith cfg [] [.f32] [i] lf none) = .ok ([j], floatF32Store) := by
  rw [elabFuncWith_f32_setup,
    elabFuncWithBody_f32_single cfg env lf i j s2 hseq hj hs hl]
  rfl

theorem elabAt_float_step (cfg : Config) (s : String) (loc : Loc) (hints : Hints)
    (n : Nat) (env : ModuleEnv) (st : State) (ht : Literal.floatType s = .float) :
    ((elabAt cfg (n + 1) (.mk (.float s) loc hints)).run env).run st =
      .ok (.mk (.float s) ⟨#[st.store.nodes.size], loc⟩ hints,
        { st with store := { st.store with nodes := st.store.nodes.push (Node.root InferredType.float) } }) := by
  rw [elabAt]
  simp only [elabDescWith, Instr.desc, Instr.info, Instr.hints]
  unfold Literal.floatType at ht
  split at ht <;> simp_all [Literal.floatType, fresh, bind, ReaderT.bind, StateT.bind,
    Except.bind, pure, ReaderT.pure, StateT.pure, ReaderT.run, StateT.run, get,
    getThe, MonadStateOf.get, StateT.get, modifyGet, MonadStateOf.modifyGet,
    StateT.modifyGet, liftM, monadLift, MonadLift.monadLift, MonadLiftT.monadLift,
    Store.make] <;> rfl

theorem seq_single_float_f32 (cfg : Config) (s : String) (loc : Loc) (hints : Hints)
    (env : ModuleEnv) (st : State) (ht : Literal.floatType s = .float)
    (hholes : st.holes = []) (_hargs : st.blockArgs = #[]) :
    ∃ st', ((seqWith (elabWith cfg) [.mk (.float s) loc hints]
      (some (⟨.f32, none⟩, elabCheckedWith cfg))).run env).run st =
      .ok (([.mk (.float s) ⟨#[st.store.nodes.size], loc⟩ hints],
        #[st.store.nodes.size], true), st') ∧
      st'.store = { st.store with nodes := st.store.nodes.push (Node.root InferredType.float) } ∧
      st'.reachable = true := by
  let prep : State := { st with reachable := true, holes := [], blockArgs := #[] }
  let st' : State :=
    { prep with store := { prep.store with nodes := prep.store.nodes.push (Node.root InferredType.float) } }
  have hj : ((elabWith cfg (.mk (.float s) loc hints)).run env).run prep =
      .ok (.mk (.float s) ⟨#[st.store.nodes.size], loc⟩ hints, st') := by
    simpa [elabWith, dispatchFuel, prep, st'] using
      (elabAt_float_step cfg s loc hints 99999 env prep ht)
  have hseq := Silmaril.Wasm.Wax.Full.Decompile.Param.seqWith_single
    (elabWith cfg) (.mk (.float s) loc hints)
    (some (⟨.f32, none⟩, elabCheckedWith cfg)) env st st'
    (.mk (.float s) ⟨#[st.store.nodes.size], loc⟩ hints) st.store.nodes.size
    (by simp [holeEvents_eq, holeEvents.prefix, holeEvents.children, Instr.desc])
    (by rfl) (by rfl) (by rfl) (by rfl) hj
    (by rfl) (by simp [prep, st']) (by simp [prep, st'] at _hargs ⊢)
  let final : State := { st' with locals := st.locals, holes := st.holes, blockArgs := #[], seqUninit := st'.uninit, uninit := st.uninit ++ st'.uninit.filter (· ∉ st.uninit) }
  refine ⟨final, ?_, ?_, ?_⟩
  · simpa [final, st', prep, hholes] using hseq
  · simp [final, st', prep]
  · simp [final, st', prep]

theorem seq_single_float_f32_mag (cfg : Config) (b : BitVec 32) (loc : Loc) (hints : Hints)
    (env : ModuleEnv) (st : State)
    (ht : Literal.floatType (floatMag 8 23 b.toNat) = .float)
    (hholes : st.holes = []) (_hargs : st.blockArgs = #[]) :
    ∃ st', ((seqWith (elabWith cfg)
      [.mk (.float (floatMag 8 23 b.toNat)) loc hints]
      (some (⟨.f32, none⟩, elabCheckedWith cfg))).run env).run st =
      .ok (([.mk (.float (floatMag 8 23 b.toNat))
          ⟨#[st.store.nodes.size], loc⟩ hints], #[st.store.nodes.size], true), st') ∧
      st'.store = { st.store with nodes := st.store.nodes.push (Node.root InferredType.float) } ∧
      st'.reachable = true := by
  exact seq_single_float_f32 cfg (floatMag 8 23 b.toNat) loc hints env st ht hholes _hargs

theorem floatType_zero : Literal.floatType "0x0p+0" = .float := by
  simp [Literal.floatType, Literal.isFloat32, floatMag, Decompile.Convert.floatMagnitude,
    Literal.finiteParts, Literal.splitAt, Literal.digits, Literal.digitVal, Literal.expo,
    Literal.scaled]

theorem floatType_inf : Literal.floatType "inf" = .float := by
  simp [Literal.floatType, Literal.isFloat32]

theorem floatType_nan : Literal.floatType "nan" = .float := by
  simp [Literal.floatType, Literal.isFloat32]

theorem seq_single_float_f32_zero (cfg : Config) (loc : Loc) (hints : Hints)
    (env : ModuleEnv) (st : State) (hholes : st.holes = []) (_hargs : st.blockArgs = #[]) :
    ∃ st', ((seqWith (elabWith cfg) [.mk (.float "0x0p+0") loc hints]
      (some (⟨.f32, none⟩, elabCheckedWith cfg))).run env).run st =
      .ok (([.mk (.float "0x0p+0") ⟨#[st.store.nodes.size], loc⟩ hints],
        #[st.store.nodes.size], true), st') ∧
      st'.store = { st.store with nodes := st.store.nodes.push (Node.root InferredType.float) } ∧
      st'.reachable = true := by
  simpa using
    (seq_single_float_f32 cfg "0x0p+0" loc hints env st floatType_zero hholes _hargs)

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FloatSingleton
