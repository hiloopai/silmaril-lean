module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.Stack.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Steps
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Steps
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Frame

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Example18.Entry
open Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS
open Callee.Read.Scoped (closed)
open Callee.Read.Scoped.Protected (redex)
open Callee.Read.Scoped.Protected.Nested (Scope)
open PhaseScheduler (Model Slot)
open PhaseScheduler.Peer (Keeps)
open OpenCall (seq callExpr Program)
open Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped (checked)
open Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body (dispatch_head dispatch bind_head)

theorem running (innerFrames : List Source.Frame) (scopes : List Scope) (rest expr : Source.Expr) :
    asThread (Source.fill (innerFrames ++ frames scopes rest) expr) = .inl (Source.fill (innerFrames ++ frames scopes rest) expr) := by
  simp only [frames, ← List.append_assoc, Source.fill, List.foldl_append]
  rfl

theorem running_here (scopes : List Scope) (rest expr : Source.Expr) :
    asThread (Source.fill (frames scopes rest) expr) = .inl (Source.fill (frames scopes rest) expr) :=
  running [] scopes rest expr

theorem running_cons (frame : Source.Frame) (scopes : List Scope) (rest expr : Source.Expr) :
    asThread (Source.fill (frame :: frames scopes rest) expr) =
      .inl (Source.fill (frame :: frames scopes rest) expr) :=
  running [frame] scopes rest expr

private theorem unchanged {t s : Sparse.State} (p : Sparse.Place) : Keeps p t t ∧ Keeps p s s :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

private theorem pure {m : Model} {plan : List ScopeSite} {reads : Sparse.Place → Prop} {pending : Source.Expr → Source.Expr → Prop} {scopes : List Scope}
    {t s : Sparse.State} {eT eS a b : Source.Expr}
    (target : Source.PrimStep (Allocation.Head m.targetProgram) eT t a t [])
    (source : Source.PrimStep (Allocation.Head m.sourceProgram) eS s b s [])
    (after : Local m plan reads
      (.inl (Source.fill (frames scopes m.restFT) a), t) (.inl (Source.fill (frames scopes m.restFS) b), s)) :
    AdvanceUsing m plan reads pending t s (Source.fill (frames scopes m.restFT) eT) (Source.fill (frames scopes m.restFS) eS) := by
  obtain ⟨stepT, unique⟩ := checked (frames scopes m.restFT) target
  have stepS := (checked (frames scopes m.restFS) source).1
  have shapeT := running [] scopes m.restFT a
  have shapeS := running [] scopes m.restFS b
  exact ⟨_, _, _, _, stepT, unique, stepS,
    .inl (by rwa [show asThread (Source.fill (frames scopes m.restFT) a) = _ from shapeT,
      show asThread (Source.fill (frames scopes m.restFS) b) = _ from shapeS]),
    fun p _ => unchanged p⟩

/-- Binding an outer ID never rewrites the next scope's local ID. -/
private theorem body_subst (plan : List ScopeSite) (call : CallId) :
    (body plan).subst "scopeId" (.val [.callId call]) = body plan := by
  cases plan with
  | nil => simp only [body, Expr.subst.eq_17]
  | cons node rest =>
    simp only [body, Expr.subst.eq_13, Expr.subst.eq_19, ite_true]

theorem bind_id {program : Program} (s : Sparse.State) (node : ScopeSite) (todo : List ScopeSite) (call : CallId) :
    Source.PrimStep (Allocation.Head program)
      (.letE (some "scopeId") (.val [.callId call]) (withId node (body todo) (.var "scopeId"))) s
      (withId node (body todo) (.val [.callId call])) s [] := by
  have applied : (withId node (body todo) (.var "scopeId")).bindResult (some "scopeId") (.val [.callId call]) =
      withId node (body todo) (.val [.callId call]) := by
    simp only [Expr.bindResult, withId, continuation, closeWith, seq, Option.elim_some, Expr.subst.eq_13,
      reduceCtorEq, ite_false, Expr.subst.eq_2, Expr.subst.eq_17, Expr.subst.eq_1, ite_true, Result.toExpr,
      Expr.subst.eq_3, body_subst]
  rw [← applied]
  exact bind_head

private theorem waiting_advance {m : Model} {plan : List ScopeSite} {reads : Sparse.Place → Prop} {pending : Source.Expr → Source.Expr → Prop}
    {scopes : List Scope} {node : ScopeSite} {todo : List ScopeSite} {call : CallId} {e : Source.Expr}
    {t s : Sparse.State} (programs : ScopePrograms m plan reads) (stage : Waiting node todo call e)
    (waiting : Pending m plan reads scopes node todo call t s) :
    AdvanceUsing m plan reads pending t s (Source.fill (frames scopes m.restFT) e) (Source.fill (frames scopes m.restFS) e) := by
  cases stage with
  | bind =>
    exact pure (bind_id t node todo call) (bind_id s node todo call) (.pending .dispatch waiting)
  | dispatch =>
    cases waiting with
    | @opened priorT priorS before =>
      obtain ⟨_, _, atT, atS, bodies⟩ := programs.helpers node (before.upcoming node (by simp))
      obtain ⟨bodyT, bodyS⟩ := bodies priorS.nextCall
      let rest := continuation (.val [.callId priorS.nextCall]) (body todo)
      have target := dispatch (s := initCall priorT) (rest := rest) (arg := .val [.callId priorS.nextCall]) atT
      have source := dispatch (s := initCall priorS) (rest := rest) (arg := .val [.callId priorS.nextCall]) atS
      rw [bodyT] at target
      rw [bodyS] at source
      exact pure target source (.pending .retag (.opened before))
  | retag =>
    cases waiting with
    | @opened priorT priorS before =>
      let frame := Source.Frame.letRhs none (continuation (.val [.callId priorS.nextCall]) (body todo))
      have now := Callee.Read.Scoped.Protected.Stack.Pending.opened (site := node.site) before.held
        (before.sites node (by simp)) (before.fresh node (by simp))
      obtain ⟨⟨target, unique, source, _⟩, held⟩ :=
        Callee.Read.Scoped.Protected.Stack.retag_pending now
          (frame :: frames scopes m.restFT) (frame :: frames scopes m.restFS)
      have after := after_retag programs.readSite before held
      refine ⟨_, _, _, _, target, unique, source, ?_, ?_⟩
      · exact .inl (by
          rw [running_cons frame, running_cons frame]
          exact .tagged after)
      · intro p apart
        have away := apart node (before.upcoming node (by simp))
        exact ⟨⟨rfl, by simp [retagRoot, replaceBlock, away]⟩, ⟨rfl, by simp [retagRoot, replaceBlock, away]⟩⟩

private theorem body_advance {m : Model} {plan : List ScopeSite} {reads : Sparse.Place → Prop} {pending : Source.Expr → Source.Expr → Prop}
    {scopes : List Scope} {todo : List ScopeSite} {t s : Sparse.State} (before : Frame m plan reads scopes todo t s) :
    AdvanceUsing m plan reads pending t s (Source.fill (frames scopes m.restFT) (body todo))
      (Source.fill (frames scopes m.restFS) (body todo)) := by
  cases todo with
  | nil =>
    cases scopes with
    | nil =>
      obtain ⟨target, unique⟩ := checked [] (bind_head (program := m.targetProgram) (s := t)
        (v := .poison) (binder := none) (body := m.restFT))
      have source := (checked [] (bind_head (program := m.sourceProgram) (s := s)
        (v := .poison) (binder := none) (body := m.restFS))).1
      exact ⟨_, _, _, _, target, unique, source, .inr (.copy before.ready), fun p _ => unchanged p⟩
    | cons top scopes =>
      exact pure (scopes := scopes) bind_head bind_head (.closing before)
  | cons node todo =>
    let frame := Source.Frame.letRhs (some "scopeId") (withId node (body todo) (.var "scopeId"))
    obtain ⟨⟨target, unique, source⟩, _⟩ := Callee.Read.Scoped.Protected.Stack.open_pending before.held
      (before.sites node (by simp)) (before.fresh node (by simp))
      (frame :: frames scopes m.restFT) (frame :: frames scopes m.restFS)
    refine ⟨_, _, _, _, target, unique, source, ?_, fun _ _ => ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩
    exact .inl (by rw [running_cons frame, running_cons frame]; exact .pending .bind (.opened before))

theorem advance_using {m : Model} {plan : List ScopeSite} {reads : Sparse.Place → Prop} {pending : Source.Expr → Source.Expr → Prop}
    {t s : Slot} {eT eS : Source.Expr} (programs : ScopePrograms m plan reads)
    (phase : Local m plan reads t s) (runT : t.1 = .inl eT) (runS : s.1 = .inl eS) :
    AdvanceUsing m plan reads pending t.2 s.2 eT eS := by
  cases phase <;> cases runT <;> cases runS
  case dispatch t s before =>
    obtain ⟨_, _, lookupT, lookupS, appT, appS⟩ := programs.f
    have target := dispatch_head (s := t) (arg := m.argFT) lookupT
    have source := dispatch_head (s := s) (arg := m.argFS) lookupS
    rw [appT] at target
    rw [appS] at source
    exact pure target source (.body before)
  case body before => exact body_advance before
  case pending stage before => exact waiting_advance programs stage before
  case tagged before => exact pure bind_head bind_head (.body before)
  case closing top scopes t s before =>
    let frame := Source.Frame.letRhs none (.val [.poison])
    obtain ⟨⟨target, unique, source, _, _, _, _⟩, rest⟩ := Callee.Read.Scoped.Protected.Stack.pop before.held
      (frame :: frames scopes m.restFT) (frame :: frames scopes m.restFS)
    refine ⟨_, _, _, _, target, unique, source, ?_, fun _ _ => ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩
    exact .inl (by rw [running_cons frame, running_cons frame]; exact .closed (after_close before rest))
  case closed before => exact pure bind_head bind_head (.body before)

theorem advance {m : Model} {plan : List ScopeSite} {reads : Sparse.Place → Prop} {depth : Bool}
    {t s : Slot} {eT eS : Source.Expr} (programs : ProgramsAt m plan reads depth)
    (phase : Local m plan reads t s) (runT : t.1 = .inl eT) (runS : s.1 = .inl eS) :
    AdvanceAt m plan reads depth t.2 s.2 eT eS :=
  advance_using programs.scopes phase runT runS

theorem source_running {m : Model} {plan : List ScopeSite} {reads : Sparse.Place → Prop} {t s : Slot}
    (phase : Local m plan reads t s) : ∃ eS, s.1 = .inl eS := by
  cases phase <;> exact ⟨_, rfl⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS
