module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Nested.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.Stack.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Steps
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Steps
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.World
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Nested.World

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Nested

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Example18.Entry
open Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected (Reborrow)
open Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Nested
open Callee.Read.Scoped (closed)
open Callee.Read.Scoped.Protected (redex)
open OpenCall (Program seq callExpr)
open PhaseScheduler (Model Slot)
open PhaseScheduler.Peer (Keeps)
open Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped (checked)
open Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body (dispatch_head bind_head)
open Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected
  (open_frame acquired_frame_for closed_frame_for)

private theorem unchanged {t s : Sparse.State} (p : Sparse.Place) : Keeps p t t ∧ Keeps p s s :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

private theorem pure {m : Model} {outer inner : Reborrow} {reads : Sparse.Place → Prop}
    {t s : Sparse.State} {eT eS a b : Source.Expr}
    (target : Source.PrimStep (Allocation.Head m.targetProgram) eT t a t [])
    (source : Source.PrimStep (Allocation.Head m.sourceProgram) eS s b s [])
    (after : Local m outer inner reads (.inl (seq a m.restFT), t) (.inl (seq b m.restFS), s)) :
    Advance m outer inner reads t s (seq eT m.restFT) (seq eS m.restFS) :=
  let ⟨stepT, unique⟩ := checked [.letRhs none m.restFT] target
  let stepS := (checked [.letRhs none m.restFS] source).1
  ⟨_, _, _, _, stepT, unique, stepS, .inl after, fun p _ => unchanged p⟩

theorem bind_outer {program : Program} (s : Sparse.State) (inner : Reborrow) (a : CallId) :
    Source.PrimStep (Allocation.Head program)
      (.letE (some "outerId") (.val [.callId a]) (outerBody inner (.var "outerId"))) s
      (seq (callExpr "hOuter" (.val [.callId a])) (innerEntry inner (.val [.callId a]))) s [] := by
  have out : (outerBody inner (.var "outerId")).bindResult (some "outerId") (.val [.callId a]) =
      seq (callExpr "hOuter" (.val [.callId a])) (innerEntry inner (.val [.callId a])) := by
    simp [Expr.bindResult, outerBody, innerEntry, innerBody, seq, callExpr, Expr.subst, Result.toExpr]
  rw [← out]
  exact bind_head

theorem bind_inner {program : Program} (s : Sparse.State) (inner : Reborrow) (a b : CallId) :
    Source.PrimStep (Allocation.Head program)
      (.letE (some "innerId") (.val [.callId b]) (innerBody inner (.val [.callId a]) (.var "innerId"))) s
      (seq (callExpr "hInner" (.val [.callId b])) (closeInner inner a b)) s [] := by
  have out : (innerBody inner (.val [.callId a]) (.var "innerId")).bindResult (some "innerId") (.val [.callId b]) =
      seq (callExpr "hInner" (.val [.callId b])) (closeInner inner a b) := by
    simp [Expr.bindResult, innerBody, closeInner, closeOuter, Callee.Read.Scoped.Protected.closeThenCopy, seq,
      callExpr, Expr.subst, Result.toExpr]
  rw [← out]
  exact bind_head

private theorem dispatch_helper {m : Model} {outer inner site : Reborrow} {reads : Sparse.Place → Prop}
    {t s : Sparse.State} {name : String} {call : CallId} {rest : Source.Expr}
    (helper : HelperBodies m.targetProgram m.sourceProgram name site)
    (after : Local m outer inner reads
      (.inl (seq (seq (redex site.location site.old call) rest) m.restFT), t)
      (.inl (seq (seq (redex site.location site.old call) rest) m.restFS), s)) :
    Advance m outer inner reads t s
      (seq (seq (callExpr name (.val [.callId call])) rest) m.restFT)
      (seq (seq (callExpr name (.val [.callId call])) rest) m.restFS) := by
  obtain ⟨_, _, lookupT, lookupS, bodies⟩ := helper
  obtain ⟨bodyT, bodyS⟩ := bodies call
  have target := Callee.Read.Body.dispatch (s := t) (rest := rest) (arg := .val [.callId call]) lookupT
  have source := Callee.Read.Body.dispatch (s := s) (rest := rest) (arg := .val [.callId call]) lookupS
  rw [bodyT] at target
  rw [bodyS] at source
  exact pure target source after

private theorem retag_keeps {site : Reborrow} {call : CallId} {t s : Sparse.State}
    (p : Sparse.Place) (apart : p.location.1 ≠ site.location.1) :
    Keeps p t (retagRoot t site.location site.old call site.root) ∧
      Keeps p s (retagRoot s site.location site.old call site.root) :=
  ⟨⟨rfl, by simp [retagRoot, replaceBlock, apart]⟩, ⟨rfl, by simp [retagRoot, replaceBlock, apart]⟩⟩

private theorem outer_retag {m : Model} {outer inner : Reborrow} {reads : Sparse.Place → Prop}
    {a : CallId} {t s : Sparse.State} {e : Source.Expr} (programs : Programs m outer inner reads)
    (stage : Retag outer "hOuter" a (innerEntry inner (.val [.callId a])) e)
    (held : OpenOuter m outer inner reads a t s) :
    Advance m outer inner reads t s (seq e m.restFT) (seq e m.restFS) := by
  cases stage with
  | dispatch => exact dispatch_helper programs.outerHelper (.retagOuter .redex held)
  | redex =>
    let frame := Source.Frame.letRhs none (innerEntry inner (.val [.callId a]))
    obtain ⟨target, unique, source, live⟩ := Callee.Read.Scoped.Protected.acquire
      held.outer.frame.world held.outer.targetWF held.outer.site held.outer.bounds
      [frame, .letRhs none m.restFT] [frame, .letRhs none m.restFS]
    have after := acquired_frame_for (fun p hp => (programs.readSite p hp).1) held.outer live
    exact ⟨_, _, _, _, target, unique, source,
      .inl (.outerOnly .discard ⟨after, retag_site held.inner programs.apart, owners_next held.outer.bounds⟩),
      fun p apart => retag_keeps p apart.1⟩

private theorem inner_open {m : Model} {outer inner : Reborrow} {reads : Sparse.Place → Prop}
    {a : CallId} {x : Sparse.NumericTag} {t s : Sparse.State} {e : Source.Expr}
    (programs : Programs m outer inner reads) (stage : BeforeInnerOpen outer inner a x e)
    (held : OuterOnly m outer inner reads a x t s) :
    Advance m outer inner reads t s (seq e m.restFT) (seq e m.restFS) := by
  cases stage with
  | discard => exact pure bind_head bind_head (.outerOnly .opening held)
  | opening =>
    let frame := Source.Frame.letRhs (some "innerId") (innerBody inner (.val [.callId a]) (.var "innerId"))
    have stack := Callee.Read.Scoped.Protected.Stack.of_one (scope := reborrowScope outer a x)
      held.outer.world held.bounds
    let site : Callee.Read.Scoped.Protected.Stack.Reborrow := ⟨inner.location, inner.old, inner.root⟩
    have apart : Callee.Read.Scoped.Protected.Stack.Away site.location.1 [reborrowScope outer a x] := by
      intro scope member
      cases List.mem_singleton.mp member
      exact programs.apart
    obtain ⟨⟨target, unique, source⟩, _⟩ := Callee.Read.Scoped.Protected.Stack.open_pending
      stack (site := site) held.inner apart [frame, .letRhs none m.restFT] [frame, .letRhs none m.restFS]
    exact ⟨_, _, _, _, target, unique, source, .inl (.bindInner (.opened held)),
      fun _ _ => ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩

private theorem inner_retag {m : Model} {outer inner : Reborrow} {reads : Sparse.Place → Prop}
    {a b : CallId} {x : Sparse.NumericTag} {t s : Sparse.State} {e : Source.Expr}
    (programs : Programs m outer inner reads) (stage : Retag inner "hInner" b (closeInner inner a b) e)
    (held : OpenInner m outer inner reads a x b t s) :
    Advance m outer inner reads t s (seq e m.restFT) (seq e m.restFS) := by
  cases stage with
  | dispatch => exact dispatch_helper programs.innerHelper (.retagInner .redex held)
  | redex =>
    cases held with
    | @opened priorT priorS before =>
      let frame := Source.Frame.letRhs none (closeInner inner a priorS.nextCall)
      have stack := Callee.Read.Scoped.Protected.Stack.of_one (scope := reborrowScope outer a x)
        before.outer.world before.bounds
      let site : Callee.Read.Scoped.Protected.Stack.Reborrow := ⟨inner.location, inner.old, inner.root⟩
      have apart : Callee.Read.Scoped.Protected.Stack.Away site.location.1 [reborrowScope outer a x] := by
        intro scope member
        cases List.mem_singleton.mp member
        exact programs.apart
      obtain ⟨⟨target, unique, source, _⟩, held⟩ := Callee.Read.Scoped.Protected.Stack.retag_pending
        (.opened (site := site) stack before.inner apart)
        [frame, .letRhs none m.restFT] [frame, .letRhs none m.restFS]
      exact ⟨_, _, _, _, target, unique, source, .inl (.both .discard (both_frame programs before held)),
        fun p apart => retag_keeps p apart.2⟩

private theorem inner_close {m : Model} {outer inner : Reborrow} {reads : Sparse.Place → Prop}
    {a b : CallId} {x y : Sparse.NumericTag} {t s : Sparse.State} {e : Source.Expr}
    (stage : BeforeInnerClose inner a b y e) (held : BothLive m outer inner reads a b x y t s) :
    Advance m outer inner reads t s (seq e m.restFT) (seq e m.restFS) := by
  cases stage with
  | discard => exact pure bind_head bind_head (.both .close held)
  | close =>
    let frame := Source.Frame.letRhs none (closeOuter inner a)
    obtain ⟨⟨target, unique, source, _, _, _, _⟩, _⟩ := Callee.Read.Scoped.Protected.Stack.pop held.held
      [frame, .letRhs none m.restFT] [frame, .letRhs none m.restFS]
    have resumed := Callee.Read.Scoped.Protected.Stack.resumed_top held.held (.inl rfl)
    exact ⟨_, _, _, _, target, unique, source, .inl (.closingOuter .discard
      ⟨held.afterInner, resumed⟩),
      fun _ _ => ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩

private theorem outer_close {m : Model} {outer inner : Reborrow} {reads : Sparse.Place → Prop}
    {a : CallId} {x : Sparse.NumericTag} {t s : Sparse.State} {e : Source.Expr}
    (programs : Programs m outer inner reads) (stage : BeforeOuterClose inner a e)
    (held : ClosingOuter m outer inner reads a x t s) :
    Advance m outer inner reads t s (seq e m.restFT) (seq e m.restFS) := by
  cases stage with
  | discard => exact pure bind_head bind_head (.closingOuter .close held)
  | close =>
    let frame := Source.Frame.letRhs none (copy inner)
    obtain ⟨target, unique, source, _, _, _, _⟩ := Callee.Read.Scoped.Protected.close held.outer.world
      [frame, .letRhs none m.restFT] [frame, .letRhs none m.restFS]
    exact ⟨_, _, _, _, target, unique, source, .inl (.resumed .discard
      ⟨closed_frame_for (fun p hp => (programs.readSite p hp).1) held.outer, held.resumed⟩),
      fun _ _ => ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩

theorem advance {m : Model} {outer inner : Reborrow} {reads : Sparse.Place → Prop}
    {t s : Slot} {eT eS : Source.Expr} (programs : Programs m outer inner reads)
    (phase : Local m outer inner reads t s) (runT : t.1 = .inl eT) (runS : s.1 = .inl eS) :
    Advance m outer inner reads t.2 s.2 eT eS := by
  cases phase <;> cases runT <;> cases runS
  case dispatch t s held =>
    obtain ⟨_, _, lookupT, lookupS, bodyT, bodyS⟩ := programs.f
    have target := dispatch_head (s := t) (arg := m.argFT) lookupT
    have source := dispatch_head (s := s) (arg := m.argFS) lookupS
    rw [bodyT] at target
    rw [bodyS] at source
    exact pure target source (.opening held)
  case opening held =>
    let frame := Source.Frame.letRhs (some "outerId") (outerBody inner (.var "outerId"))
    obtain ⟨target, unique, source, opened⟩ := open_frame held.outer
      [frame, .letRhs none m.restFT] [frame, .letRhs none m.restFS]
    exact ⟨_, _, _, _, target, unique, source, .inl (.bindOuter ⟨opened, init_site held.inner⟩),
      fun _ _ => ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩
  case bindOuter a t s held => exact pure (bind_outer t inner a) (bind_outer s inner a) (.retagOuter .dispatch held)
  case retagOuter stage held => exact outer_retag programs stage held
  case outerOnly stage held => exact inner_open programs stage held
  case bindInner a b _ t s held =>
    exact pure (bind_inner t inner a b) (bind_inner s inner a b) (.retagInner .dispatch held)
  case retagInner stage held => exact inner_retag programs stage held
  case both stage held => exact inner_close stage held
  case closingOuter stage held => exact outer_close programs stage held
  case resumed stage held =>
    cases stage with
    | discard => exact pure bind_head bind_head (.resumed .copy held)
    | copy =>
      obtain ⟨_, _, rel, target, unique, source⟩ := Callee.Read.Scoped.Protected.copy_byte held.byte
        [.letRhs none m.restFT] [.letRhs none m.restFS]
      exact ⟨_, _, _, _, target, unique, source, .inl (.result rel held.parent), fun p _ => unchanged p⟩
  case result v w t s rel held =>
    obtain ⟨target, unique⟩ := checked [] (bind_head (program := m.targetProgram) (s := t)
      (v := v) (binder := none) (body := m.restFT))
    have source := (checked [] (bind_head (program := m.sourceProgram) (s := s)
      (v := w) (binder := none) (body := m.restFS))).1
    exact ⟨_, _, _, _, target, unique, source, .inr (.copy held), fun p _ => unchanged p⟩

theorem source_running {m : Model} {outer inner : Reborrow} {reads : Sparse.Place → Prop} {t s : Slot}
    (phase : Local m outer inner reads t s) : ∃ eS, s.1 = .inl eS := by
  cases phase <;> exact ⟨_, rfl⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Nested
