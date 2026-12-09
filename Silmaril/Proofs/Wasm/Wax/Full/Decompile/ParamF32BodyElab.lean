module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.F32BodyElab.Defs
public import Silmaril.Wasm.Wax.Full.Elab.Registry.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatSingleton.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElabEntry.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.F32CastDispatch.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.F32NegCastDispatch.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.F32ClassifierFinite.Thms

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.F32BodyElab

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.F32BodyElab
open Silmaril.Wasm.Wax.Full.Decompile.Param.F32CastDispatch

theorem castDispatch (refs : List (String × String × Bool)) (env : ModuleEnv) (s : State)
    (b : BitVec 32) (lo lop li lc : Loc)
    (hs : s.store = { nodes := #[.root (.valtype ⟨.f32, none⟩)] }) :
    ((elabWith (configWith refs false) (f32LitAt b lo lop li lc)).run env).run s =
      .ok (constF32ElabTyped b lo lop li lc, { s with store := f32CastStore }) := by
  unfold f32LitAt constF32ElabTyped
  split
  · exact F32NegCastDispatch.elabWith_f32NegCast_bits refs env s b li {} lop lo {} lc {} hs
  · exact elabWith_f32Cast refs env s _ lo {} lc {} (F32ClassifierFinite.floatType_f32 b) hs

theorem holeEvents_f32Lit (b : BitVec 32) (lo lop li lc : Loc) :
    (holeEvents (f32LitAt b lo lop li lc)).filter (·.1) = [] := by
  have hfl : ∀ (s : String) (l : Loc) (h : Hints),
      holeEvents (.mk (.float s) l h) = [(false, l)] := by
    intro s l h; rw [holeEvents_eq]
    simp [Instr.desc, Instr.info, holeEvents.prefix, holeEvents.children]
  have hneg : ∀ (s : String) (op : Located UnOp) (l l' : Loc) (h h' : Hints),
      holeEvents (.mk (.unOp op (.mk (.float s) l' h')) l h) = [(false, l'), (false, l)] := by
    intro s op l l' h h'; rw [holeEvents_eq]
    simp [Instr.desc, Instr.info, holeEvents.prefix, holeEvents.children, hfl]
  simp only [f32LitAt, F32NegCastDispatch.f32NegCastAt, F32NegCastDispatch.negFloatAt, f32CastAt]
  split <;> (rw [holeEvents_eq]; simp [Instr.desc, Instr.info, holeEvents.prefix,
    holeEvents.children, hfl, hneg])

theorem checkValues_f32 (h : Hooks) (loc : Loc) (env : ModuleEnv) (s : State)
    (hs : s.store = f32CastStore) :
    ((checkValues h loc #[2] #[0]).run env).run s = .ok ((), s) := by
  have hr : s.store.get 0 = .valtype ⟨.f32, none⟩ := by rw [hs]; rfl
  have hv : s.store.get 2 = .valtype ⟨.f32, none⟩ := by rw [hs]; rfl
  simp [checkValues, checkWith, check, getT, hr, hv, forIn, ForIn.forIn,
    bind, ReaderT.bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get,
    pure, ReaderT.pure, StateT.pure, Except.pure, liftM, monadLift, MonadLift.monadLift,
    MonadLiftT.monadLift, ReaderT.run, StateT.run, ValType.same]

theorem elabFuncWith_constF32 (refs : List (String × String × Bool)) (env : ModuleEnv)
    (b : BitVec 32) (lo lop li lc lf : Loc) :
    Elab.run env (elabFuncWith (configWith refs false) [] [.f32] [f32LitAt b lo lop li lc] lf
      none) = .ok ([constF32ElabTyped b lo lop li lc], f32CastStore) := by
  rw [FloatSingleton.elabFuncWith_f32_setup]
  let cfg := configWith refs false
  let s : State := FloatSingleton.floatElabSeqState
  have hj := castDispatch refs env
    { s with reachable := true, holes := [], blockArgs := #[] } b lo lop li lc rfl
  have hseq := Decompile.Param.seqWith_single (elabWith cfg) (f32LitAt b lo lop li lc)
    (some (⟨.f32, none⟩, elabCheckedWith cfg)) env s _ _ 2 (holeEvents_f32Lit b lo lop li lc)
    (by simp only [f32LitAt]; split <;> rfl) (by simp only [f32LitAt]; split <;> rfl)
    (by simp only [f32LitAt]; split <;> rfl) (by simp only [f32LitAt]; split <;> rfl) hj
    (by simp only [constF32ElabTyped]; split <;> rfl) rfl rfl
  simp only [ReaderT.run, StateT.run] at hseq
  have hres := FloatSingleton.resolveValType_f32 env lf FloatSingleton.floatElabSetupState
  simp only [elabFuncWithBody, withLabel, mkHooks, hooksOf]
  simp only [bind, ReaderT.bind, StateT.bind, Except.bind, Functor.map, StateT.map,
    hres, get, getThe, MonadStateOf.get, StateT.get, modify, modifyGet,
    MonadStateOf.modifyGet, StateT.modifyGet, liftM, monadLift, MonadLift.monadLift,
    MonadLiftT.monadLift, pure, Except.pure, Option.map, ReaderT.run, StateT.run]
  erw [hseq]
  simp only [s, FloatSingleton.floatElabSeqState]
  have hret : ∀ b', retagLastBlock [constF32ElabTyped b lo lop li lc] #[2] b' #[0] = false := by
    intro b'; unfold constF32ElabTyped; split <;> cases b' <;> rfl
  simp only [bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind, StateT.modifyGet,
    List.tail_cons, ReaderT.pure, ReaderT.bind, hret, Bool.false_eq_true, ↓reduceIte,
    Array.size_singleton, List.length_singleton, beq_self_eq_true]
  have hcv : ∀ (h : Hooks) (σ : State), σ.store = f32CastStore →
      checkValues h lf #[2] #[0] env σ = .ok ((), σ) := by
    intro h σ hσ
    simpa only [ReaderT.run, StateT.run] using checkValues_f32 h lf env σ hσ
  rw [hcv _ _ rfl]
  rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.F32BodyElab
