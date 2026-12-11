module

public import Silmaril.Proofs.Wasm.Wax.Full.Elab.Scoped.Dispatcher

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Elab.Scoped

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Elab.Scoped

variable {Γ Δ : List String} {is : List (Instr Loc)}

theorem body (fr : List (String × String × Bool)) (cd : Bool) (env : ModuleEnv)
    (src : Body Γ is Δ) (s : State) (ctx : Context Γ s) :
    ∃ ts st, elabSeqWith (configWith fr cd) is env (start s) =
        .ok ((ts, #[], true), frame s st s.locals) ∧
      Body Γ ts Δ ∧ Instr.mapInfoList Annot.loc ts = is ∧ Extends s.store st := by
  obtain ⟨ts, st, _, tr, typed, erase, _, ext, _⟩ :=
    traceOf src (fun i _ => production fr cd i) env s ctx
  exact ⟨ts, st, sequence tr, typed, erase, ext⟩

theorem seq (fr : List (String × String × Bool)) (cd : Bool) (env : ModuleEnv)
    (src : Body Γ is Δ) (s : State) (ctx : Context Γ s)
    (reach : s.reachable = true) (holes : s.holes = []) (args : s.blockArgs = #[])
    (init : s.uninit = []) (prev : s.seqUninit = []) :
    ∃ ts st, elabSeqWith (configWith fr cd) is env s =
        .ok ((ts, #[], true), { s with store := st }) ∧
      Body Γ ts Δ ∧ Instr.mapInfoList Annot.loc ts = is ∧ Extends s.store st := by
  obtain ⟨ts, st, run, post⟩ := body fr cd env src s ctx
  refine ⟨ts, st, ?_, post⟩
  cases s
  simp only at reach holes args init prev
  subst_vars
  exact run

private def setup (ps : List (Option Ident × ValType)) : ElabM PUnit :=
  forIn ps PUnit.unit fun p _ => do
    if let some x := p.1 then
      bindLocal x.desc (← fresh (.valtype (← resolveValType x.loc p.2))) x.loc
    pure (.yield PUnit.unit)

private theorem params (ps : List (Option Ident × ValType)) (types : ∀ p ∈ ps, p.2 = .i32)
    (env : ModuleEnv) (s : State) (ctx : Context Γ s) :
    ∃ st ls, setup ps env (start s) = .ok (PUnit.unit, frame s st ls) ∧
      Context (names ps ++ Γ) (frame s st ls) ∧ Extends s.store st := by
  induction ps generalizing Γ s with
  | nil => exact ⟨s.store, s.locals, rfl, ctx, reflExt _⟩
  | cons p ps ih =>
    obtain ⟨x, ty⟩ := p
    have he : ty = .i32 := types (x, ty) (by simp)
    subst ty
    have tail : ∀ p ∈ ps, p.2 = .i32 := fun p hp => types p (List.mem_cons_of_mem _ hp)
    cases x with
    | none =>
      obtain ⟨st, ls, run, c, e⟩ := ih tail s ctx
      refine ⟨st, ls, ?_, by simpa [names] using c, e⟩
      simp only [setup, List.forIn_cons, bind, ReaderT.bind, StateT.bind, Except.bind,
        pure, ReaderT.pure, StateT.pure, Except.pure]
      exact run
    | some x =>
      obtain ⟨st, ls, run, c, e⟩ := ih tail (push s x) (pushCtx ctx x)
      refine ⟨st, ls, ?_, by simpa [names, push, frame] using c, transExt (growExt _) e⟩
      simp only [setup, List.forIn_cons, bind, ReaderT.bind, StateT.bind, Except.bind, resolve]
      exact run

private theorem finish (cfg : Config) (env : ModuleEnv) (loc : Loc) (label : Option Label)
    (s : State) {ts : List TypedInstr} {st : Store}
    (run : elabSeqWith cfg is env
      (start { s with labels := ⟨label.map (fun x : Label => x.desc), some #[], [], false⟩ :: s.labels }) =
        .ok ((ts, #[], true),
          frame { s with labels := ⟨label.map (fun x : Label => x.desc), some #[], [], false⟩ :: s.labels }
            st s.locals)) :
    elabFuncWithBody cfg [] is loc label #[] env (start s) =
      .ok (ts, frame s st s.locals) := by
  have retag : retagLastBlock ts #[] true #[] = false := by
    unfold retagLastBlock
    split <;> rfl
  simp only [elabSeqWith, frame, start] at run
  simp [elabFuncWithBody, withLabel, mkHooks, hooksOf, start, frame, bind, ReaderT.bind,
    StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, modify, modifyGet,
    MonadStateOf.modifyGet, StateT.modifyGet, liftM, monadLift, MonadLift.monadLift, pure,
    ReaderT.pure, StateT.pure, Except.pure, run, retag]
  rfl

theorem function (fr : List (String × String × Bool)) (cd : Bool) (env : ModuleEnv)
    (ps : List (Option Ident × ValType)) (types : ∀ p ∈ ps, p.2 = .i32)
    (src : Body (names ps) is Δ) (loc : Loc) (label : Option Label) :
    ∃ ts st, Elab.run env (elabFuncWith (configWith fr cd) ps [] is loc label) = .ok (ts, st) ∧
      Body (names ps) ts Δ ∧ Instr.mapInfoList Annot.loc ts = is ∧ Extends {} st := by
  obtain ⟨st, ls, hs, ctx, ex⟩ := params ps types env {} (Γ := []) ⟨rfl, by simp⟩
  rw [List.append_nil] at ctx
  let s : State := { store := st, locals := ls }
  let inside : State := { s with labels := [⟨label.map (fun x : Label => x.desc), some #[], [], false⟩] }
  obtain ⟨ts, st', run, typed, erase, ext⟩ := body fr cd env src inside ctx
  have done := finish (configWith fr cd) env loc label s run
  refine ⟨ts, st', ?_, typed, erase, transExt ex ext⟩
  have eq : elabFuncWith (configWith fr cd) ps [] is loc label = withScope (do
      let _ ← setup ps
      modify fun s => { s with returns := #[] }
      elabFuncWithBody (configWith fr cd) [] is loc label #[]) := rfl
  rw [eq]
  change setup ps env {} = .ok (PUnit.unit, s) at hs
  change elabFuncWithBody _ _ _ _ _ _ env s = .ok (ts, { s with store := st' }) at done
  simp only [Elab.run, withScope, ReaderT.run, StateT.run, bind, ReaderT.bind, StateT.bind,
    Except.bind, get, getThe, MonadStateOf.get, StateT.get, modify, modifyGet,
    MonadStateOf.modifyGet, StateT.modifyGet, liftM, monadLift, MonadLift.monadLift, pure, Except.pure, hs]
  erw [done]
  rfl

end Silmaril.Proofs.Wasm.Wax.Full.Elab.Scoped
