module

public import Silmaril.Proofs.Wasm.Wax.Full.Elab.Scoped.Locals
public import Silmaril.Proofs.Wasm.Wax.Full.Elab.Scoped.Sequence

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Elab.Scoped

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Elab.Scoped

def enter (s : State) (l : Option Label) : State :=
  { frame s (grow s.store) s.locals with
    labels := ⟨l.map (·.desc), some #[], [], false⟩ :: s.labels }

/-- The three sequencing choices made by the registered control lane. -/
inductive Pass (ei : Recur) (env : ModuleEnv) (s : State)
    (b : List (Instr Loc)) (ts : List TypedInstr) :
    Option Label → Option (Instr Loc) → Option TypedInstr → Store → Prop where
  | plain {l st}
      (body : seqWith ei b none {} env (enter s l) =
        .ok ((ts, #[], true), frame (enter s l) st s.locals)) :
      Pass ei env s b ts l none none st
  | shared {j j' st}
      (both : seqWith ei (b ++ [j]) none {} env (enter s none) =
        .ok ((ts ++ [j'], #[], true), frame (enter s none) st s.locals))
      (len : ts.length = b.length) :
      Pass ei env s b ts none (some j) (some j') st
  | separate {l j j' st st' ls}
      (body : seqWith ei b none {} env (enter s (some l)) =
        .ok ((ts, #[], true), frame (enter s (some l)) st s.locals))
      (next : ei j env (frame s st s.locals) = .ok (j', frame s st' ls)) :
      Pass ei env s b ts (some l) (some j) (some j') st'

theorem loopRun (fr : List (String × String × Bool)) (cd : Bool)
    {ei : Recur} (ec : Check) {env : ModuleEnv} {s : State}
    {c : Instr Loc} {c' : TypedInstr} {l : Option Label}
    {b : List (Instr Loc)} {ts : List TypedInstr} {j : Option (Instr Loc)}
    {j' : Option TypedInstr} {st : Store} (bl a : Loc) (h : Hints)
    (test : ei c env (start s) = .ok (c', frame s (grow s.store) s.locals))
    (hc : c'.info.cells = #[s.store.nodes.size]) (hp : Pass ei env s b ts l j j' st) :
    elabDescWith (configWith fr cd) ei ec (.mk (.while_ l c j ⟨b, bl⟩) a h) env (start s) =
      .ok (.mk (.while_ l c' j' ⟨ts, bl⟩) (annot #[] a) h, frame s st s.locals) := by
  let cfg := configWith fr cd
  let i : Instr Loc := .mk (.while_ l c j ⟨b, bl⟩) a h
  have lane : Control.elabLane (hooksOf cfg ei ec) i none env (start s) =
      .ok (some (.mk (.while_ l c' j' ⟨ts, bl⟩) (annot #[] a) h), frame s st s.locals) := by
    have hw := checkNew (hooksOf cfg ei ec) c.info env s
    simp only [hooksOf, frame, Instr.info] at hw
    simp only [start, frame] at test
    dsimp only [i]
    cases hp with
    | plain lrun =>
      cases l <;>
        simp only [enter, frame, Option.map] at lrun <;>
        simp [Control.elabLane, Instr.desc, Instr.hints, Instr.info, hooksOf, start, frame,
          bind, ReaderT.bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get,
          modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, ReaderT.pure,
          StateT.pure, Except.pure, liftM, monadLift, MonadLift.monadLift, test, oneNew hc,
          hw, lrun, Option.mapM]
    | shared both len =>
      simp only [enter, frame, Option.map] at both
      simp [Control.elabLane, Instr.desc, Instr.hints, Instr.info, hooksOf, start, frame,
        bind, ReaderT.bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get,
        modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, ReaderT.pure,
        StateT.pure, Except.pure, liftM, monadLift, MonadLift.monadLift, test, oneNew hc,
        hw, both, ← len]
    | separate body next =>
      simp only [enter, frame, Option.map] at body
      simp only [frame] at next
      simp [Control.elabLane, Instr.desc, Instr.hints, Instr.info, hooksOf, start, frame,
        bind, ReaderT.bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get,
        modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, ReaderT.pure,
        StateT.pure, Except.pure, liftM, monadLift, MonadLift.monadLift, test, oneNew hc,
        hw, body, Option.mapM, Functor.map, StateT.map, next]
  have lanes : cfg.lanes = Control.lane :: cfg.lanes.tail := rfl
  change elabDescWith cfg ei ec i env (start s) = _
  unfold elabDescWith
  rw [lanes]
  have hd : i.desc = .while_ l c j ⟨b, bl⟩ := rfl
  simp only [hd, List.forIn_cons, Control.lane, bind, ReaderT.bind, StateT.bind,
    Except.bind, lane, pure, ReaderT.pure, StateT.pure, Except.pure]

end Silmaril.Proofs.Wasm.Wax.Full.Elab.Scoped
