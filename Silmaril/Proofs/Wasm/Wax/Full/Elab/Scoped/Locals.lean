module

public import Silmaril.Proofs.Wasm.Wax.Full.Elab.Scoped.Basic

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Elab.Scoped

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Elab.Scoped

variable {i v : Instr Loc} {Γ : List String} {ei : Recur} {ec : Check}
  {cfg : Config} {fr : List (String × String × Bool)} {cd : Bool}

theorem reads (cfg : Config) (ei : Recur) (ec : Check) (i : Instr Loc) :
    Reads i (elabDescWith cfg ei ec i) := by
  intro Γ hv env s ctx
  cases hv with
  | @char c a h => exact ⟨.mk (.char c) (annot #[s.store.nodes.size] a) h, rfl, .char, rfl, rfl⟩
  | @get x a h bound =>
    obtain ⟨l, hl, ht⟩ := lookup ctx bound
    refine ⟨.mk (.get x) (annot #[s.store.nodes.size] a) h, ?_, .get bound, rfl, rfl⟩
    simp only [elabDescWith, Instr.desc, Instr.info, Instr.hints]
    simp [resolveVariable, getT, fresh, liftM, monadLift, MonadLift.monadLift,
      ReaderT.bind, ReaderT.pure, StateT.bind, StateT.pure, StateT.get, StateT.modifyGet,
      Except.bind, Except.pure, bind, pure, get, getThe, MonadStateOf.get,
      modifyGet, MonadStateOf.modifyGet, start, frame, grow, Store.make, hl, ht]

theorem checkNew (h : Hooks) (loc : Loc) (env : ModuleEnv) (s : State) :
    checkWith h loc s.store.nodes.size i32 env (frame s (grow s.store) s.locals) =
      .ok ((), frame s (grow s.store) s.locals) := by
  simp [checkWith, check, getT, bind, ReaderT.bind, StateT.bind, Except.bind, get, getThe,
    MonadStateOf.get, StateT.get, pure, ReaderT.pure, StateT.pure, Except.pure, liftM, monadLift,
    MonadLift.monadLift, frame, newGet, i32, ValType.same]

theorem oneNew {j : TypedInstr} {k : Cell} (h : j.info.cells = #[k]) :
    one j = pure k := by
  unfold one
  rw [h]

theorem checked (fr : List (String × String × Bool)) (cd : Bool)
    (hr : Reads i (ei i)) (ec : Check) :
    Reads i (elabCheckedDescWith (configWith fr cd) ei ec i32 i) := by
  intro Γ hv env s ctx
  obtain ⟨j, hj, hty, he, hc⟩ := hr hv env s ctx
  refine ⟨j, ?_, hty, he, hc⟩
  let h := hooksOf (configWith fr cd) ei ec
  have hd : elabCheckedDescWith (configWith fr cd) ei ec i32 i env (start s) =
      (do
        let r ← ei i
        checkWith h i.info (← one r) i32
        pure r : ElabM TypedInstr) env (start s) := by
    cases hv <;> rfl
  rw [hd]
  simp only [bind, ReaderT.bind, StateT.bind, Except.bind, hj, oneNew hc,
    pure, ReaderT.pure, StateT.pure, Except.pure, checkNew]

theorem resolve (a : Loc) (env : ModuleEnv) (s : State) :
    resolveValType a .i32 env s = .ok (i32, s) := by
  simp [resolveValType, resolveValType.go, read, readThe, MonadReaderOf.read,
    MonadReader.read, ReaderT.read, bind, ReaderT.bind, StateT.bind, Except.bind, pure,
    ReaderT.pure, StateT.pure, Except.pure, i32]

theorem declareRun (cfg : Config) (ei : Recur) (ec : Check) (x : Ident) (a : Loc)
    (env : ModuleEnv) (s : State) :
    elabDescWith cfg ei ec (.mk (.let_ [(some x, some .i32)] none) a {}) env (start s) =
      .ok (.mk (.let_ [(some x, some .i32)] none) (annot #[] a) {}, push s x) := by
  simp only [elabDescWith, Instr.desc, Instr.info, Instr.hints]
  simp [List.forIn_cons, bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure,
    StateT.pure, Except.pure, resolve]
  rfl

theorem bindRun (cfg : Config) (ei : Recur) (ec : Check) (x : Ident) (a : Loc) (h : Hints)
    (env : ModuleEnv) (s : State) {j : TypedInstr}
    (hj : ec i32 v env (start s) = .ok (j, frame s (grow s.store) s.locals))
    (hc : j.info.cells = #[s.store.nodes.size]) :
    elabDescWith cfg ei ec (.mk (.let_ [(some x, some .i32)] (some v)) a h) env (start s) =
      .ok (.mk (.let_ [(some x, some .i32)] (some j)) (annot #[] a) h,
        push (frame s (grow s.store) s.locals) x) := by
  simp only [elabDescWith, Instr.desc, Instr.info, Instr.hints]
  have hw := checkNew (hooksOf cfg ei ec) v.info env s
  simp only [hooksOf, Instr.info] at hw
  simp only [Instr.info] at hc
  simp [hooksOf, List.forIn_cons, bind, ReaderT.bind, StateT.bind, Except.bind, pure,
    ReaderT.pure, StateT.pure, Except.pure, resolve, hj, hc, hw]
  rfl

theorem setRun (cfg : Config) (ei : Recur) (ec : Check) (x : Ident) (a : Loc) (h : Hints)
    (env : ModuleEnv) (s : State) {j : TypedInstr} {l : LocalInfo}
    (hl : s.locals.lookup x.desc = some l) (ht : s.store.get l.cell = .valtype i32)
    (hj : ec i32 v env (start s) = .ok (j, frame s (grow s.store) s.locals))
    (hc : j.info.cells = #[s.store.nodes.size]) :
    elabDescWith cfg ei ec (.mk (.set x none v) a h) env (start s) =
      .ok (.mk (.set x none j) (annot #[] a) h, frame s (grow s.store) s.locals) := by
  simp only [elabDescWith, Instr.desc, Instr.info, Instr.hints]
  have hw := checkNew (hooksOf cfg ei ec) v.info env s
  simp only [hooksOf, frame, Instr.info] at hw
  simp only [start, frame] at hj
  simp [hooksOf, bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure,
    Except.pure, resolveVariable, getT, get, getThe, MonadStateOf.get, StateT.get, liftM,
    monadLift, MonadLift.monadLift, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
    start, frame, hl, ht, hj, oneNew hc, hw]

end Silmaril.Proofs.Wasm.Wax.Full.Elab.Scoped
