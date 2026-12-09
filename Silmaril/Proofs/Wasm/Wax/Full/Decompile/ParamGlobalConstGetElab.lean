module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstGetElab.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ConstElabFrame.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElabEntry.Thms
public import Silmaril.Wasm.Wax.Full.Compile.Lower.GlobalStep.Thms

set_option linter.unusedSimpArgs false

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstGetElab

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Decompile.Param

theorem elabDesc_get_global (cfg : Config) (rec : Instr Loc → ElabM TypedInstr)
    (chk : IValType → Instr Loc → ElabM TypedInstr) (x : Ident) (loc : Loc) (hints : Hints)
    (env : ModuleEnv) (st : State) (m : Bool)
    (hl : st.locals.lookup x.desc = none) (hg : env.globals.lookup x.desc = some (m, .i32)) :
    ((elabDescWith cfg rec chk (.mk (.get x) loc hints)).run env).run st =
      .ok (.mk (.get x) ⟨#[st.store.nodes.size], loc⟩ hints,
        { st with store := { st.store with
          nodes := st.store.nodes.push (Node.root (.valtype ⟨.i32, none⟩)) } }) := by
  have hres := Lower.GlobalStep.resolveValType_i32 x.loc env st
  simp only [ReaderT.run, StateT.run] at hres
  simp only [elabDescWith, Instr.desc, Instr.info, Instr.hints]
  simp [resolveVariable, hl, hg, ReaderT.run, StateT.run, bind, ReaderT.bind, StateT.bind,
    Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure, get, getThe, MonadStateOf.get,
    StateT.get, read, MonadReader.read, MonadReaderOf.read, ReaderT.read, readThe, hres, fresh,
    Store.make, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, liftM, monadLift,
    MonadLift.monadLift, MonadLiftT.monadLift, annot]

theorem elabWith_get_global (cfg : Config) (x : Ident) (loc : Loc) (hints : Hints)
    (env : ModuleEnv) (st : State) (m : Bool)
    (hl : st.locals.lookup x.desc = none) (hg : env.globals.lookup x.desc = some (m, .i32)) :
    ((elabWith cfg (.mk (.get x) loc hints)).run env).run st =
      .ok (.mk (.get x) ⟨#[st.store.nodes.size], loc⟩ hints,
        { st with store := { st.store with
          nodes := st.store.nodes.push (Node.root (.valtype ⟨.i32, none⟩)) } }) := by
  rw [elabWith, show Elab.dispatchFuel = 99999 + 1 from rfl, elabAt]
  exact elabDesc_get_global cfg _ _ x loc hints env st m hl hg

theorem checkValues_i32_i32 (cfg : Config) (env : ModuleEnv) (loc : Loc) (s : State)
    (hs : s.store = constI32Store) :
    ((checkValues (mkHooks cfg) loc #[1] #[0]).run env).run s = .ok ((), s) := by
  cases s with
  | mk store locals labels returns reachable uninit holes blockArgs seqUninit replayed unfilled =>
    cases hs
    rfl

theorem seq_single_get (cfg : Config) (x : Ident) (loc : Loc) (hints : Hints)
    (env : ModuleEnv) (m : Bool) (hg : env.globals.lookup x.desc = some (m, .i32)) :
    ∃ s2, ((seqWith (elabWith cfg) [.mk (.get x) loc hints]
      (some (⟨.i32, none⟩, elabCheckedWith cfg))).run env).run constElabSeqState =
      .ok (([.mk (.get x) ⟨#[1], loc⟩ hints], #[1], true), s2) ∧
      s2.store = constI32Store ∧ s2.labels = constElabSeqState.labels := by
  let st := constElabSeqState
  let prep : State := { st with reachable := true, holes := [], blockArgs := #[] }
  let st' : State := { prep with store := { prep.store with
    nodes := prep.store.nodes.push (Node.root (.valtype ⟨.i32, none⟩)) } }
  have hj : ((elabWith cfg (.mk (.get x) loc hints)).run env).run prep =
      .ok (.mk (.get x) ⟨#[1], loc⟩ hints, st') :=
    elabWith_get_global cfg x loc hints env prep m rfl hg
  have hseq := seqWith_single (elabWith cfg) (.mk (.get x) loc hints)
    (some (⟨.i32, none⟩, elabCheckedWith cfg)) env st st' (.mk (.get x) ⟨#[1], loc⟩ hints) 1
    (by simp [holeEvents_eq, holeEvents.prefix, holeEvents.children, Instr.desc])
    (by rfl) (by rfl) (by rfl) (by rfl) hj (by rfl) (by rfl) (by rfl)
  exact ⟨_, hseq, rfl, rfl⟩

theorem elabFuncWithBody_i32_single_i32 (cfg : Config) (env : ModuleEnv) (lf : Loc)
    (i : Instr Loc) (j : TypedInstr) (s2 : State)
    (hseq : ((seqWith (elabWith cfg) [i] (some (⟨.i32, none⟩, elabCheckedWith cfg))).run env).run
      constElabSeqState = .ok (([j], #[1], true), s2))
    (hj : j.info.cells = #[1]) (hs : s2.store = constI32Store)
    (hl : s2.labels = constElabSeqState.labels) :
    ((elabFuncWithBody cfg [.i32] [i] lf none #[0]).run env).run constElabSetupState =
      .ok ([j], { s2 with labels := [], locals := [] }) := by
  have hseq' : (seqWith (elabWith cfg) [i] (some (⟨.i32, none⟩, elabCheckedWith cfg))) env
      constElabSeqState = .ok (([j], #[1], true), s2) := hseq
  have hcv := checkValues_i32_i32 cfg env lf { s2 with labels := [], locals := [] } hs
  have hcv' : (checkValues (mkHooks cfg) lf #[1] #[0]) env { s2 with labels := [], locals := [] } =
      .ok ((), { s2 with labels := [], locals := [] }) := hcv
  have hrt : retagLastBlock [j] #[1] s2.reachable #[0] = false := by
    simp [retagLastBlock, divergentInferredBlock, hj]
  have hres := Lower.GlobalStep.resolveValType_i32 lf env constElabSetupState
  simp only [ReaderT.run, StateT.run] at hres
  unfold elabFuncWithBody
  simp only [ReaderT.run, StateT.run, bind, ReaderT.bind, StateT.bind, Functor.map, StateT.map,
    hres, Option.map_none, withLabel, mkHooks, hooksOf, get, getThe,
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

theorem elabFuncWith_get_global (cfg : Config) (env : ModuleEnv) (lf : Loc) (x : Ident)
    (loc : Loc) (hints : Hints) (m : Bool) (hg : env.globals.lookup x.desc = some (m, .i32)) :
    Elab.run env (elabFuncWith cfg [] [.i32] [.mk (.get x) loc hints] lf none) =
      .ok ([.mk (.get x) ⟨#[1], loc⟩ hints], constI32Store) := by
  obtain ⟨s2, hseq, hs, hl⟩ := seq_single_get cfg x loc hints env m hg
  rw [elabFuncWith_i32_setup, elabFuncWithBody_i32_single_i32 cfg env lf _ _ s2 hseq rfl hs hl]
  simp [Except.map, hs]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstGetElab
