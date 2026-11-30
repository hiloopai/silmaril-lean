module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Steps
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.ChildRead
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Source
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Steps
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.World

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18 hiding exit
open Example18.Entry
open Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected
open Callee.Read.Scoped (inside exit)
open Callee.Read.Scoped.Protected (redex bytePlace)
open PhaseScheduler (Model Slot)
open OpenCall (seq callExpr)
open Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped (checked dispatch_plan bind_value resume)
open Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body (dispatch_head bind_head)

theorem bind_id {program : OpenCall.Program} (s : Sparse.State) (child : CallId) :
    Source.PrimStep (Allocation.Head program)
      (.letE (some "childCall") (.val [.callId child]) (callAndClose (.var "childCall"))) s
      (inside child (callExpr "h" (.val [.callId child]))) s [] := by
  have eq : (callAndClose (.var "childCall")).bindResult (some "childCall") (.val [.callId child]) =
      inside child (callExpr "h" (.val [.callId child])) := by
    have different : "nested" ≠ "childCall" := by decide
    change (callAndClose (.var "childCall")).subst "childCall" (.val [.callId child]) = _
    simp only [callAndClose, inside, callExpr, seq, Result.toExpr, Expr.subst.eq_13,
      Expr.subst.eq_2, Expr.subst.eq_17, Expr.subst.eq_3, Expr.subst.eq_1, Option.some.injEq, different,
      reduceCtorEq, ite_false, ite_true]
  rw [← eq]
  exact ⟨[], _, _, rfl, rfl, .entry (.copyBind (.bind (r := .val [.callId child]) rfl))⟩

private theorem planned {m : Model} {borrow : Reborrow} {reads : Sparse.Place → Prop}
    {t s : Sparse.State} {eT eS a b : Source.Expr}
    (target : Source.PrimStep (Allocation.Head m.targetProgram) eT t a t [])
    (source : Source.PrimStep (Allocation.Head m.sourceProgram) eS s b s [])
    (after : Phase m borrow reads (.inl (seq a m.restFT), t) (.inl (seq b m.restFS), s)) :
    Advance m borrow reads t s (seq eT m.restFT) (seq eS m.restFS) :=
  let ⟨stepT, unique⟩ := checked [.letRhs none m.restFT] target
  let stepS := (checked [.letRhs none m.restFS] source).1
  ⟨_, _, _, _, stepT, unique, stepS, after, fun _ _ => ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩

private def resultFrame (child : CallId) : Source.Frame :=
  .letRhs (some "nested") (seq (.endCall (.val [.callId child])) (.var "nested"))

private theorem retag_advance {m : Model} {borrow : Reborrow} {reads : Sparse.Place → Prop}
    {child : CallId} {t s : Sparse.State} (programs : Programs m borrow reads)
    (held : EmptyFrame m borrow reads child t s) (mode : ChildMode) :
    let e := inside child (mode.body borrow (.val [.callId child]))
    Advance m borrow reads t s (seq e m.restFT) (seq e m.restFS) := by
  let frames rest := [resultFrame child, Source.Frame.letRhs none rest]
  have keep : ∀ p : Sparse.Place, p.location.1 ≠ borrow.location.1 →
      PhaseScheduler.Peer.Keeps p t (retagRoot t borrow.location borrow.old child borrow.root) ∧
      PhaseScheduler.Peer.Keeps p s (retagRoot s borrow.location borrow.old child borrow.root) := by
    intro p apart
    exact ⟨⟨rfl, by simp [retagRoot, replaceBlock, apart]⟩, ⟨rfl, by simp [retagRoot, replaceBlock, apart]⟩⟩
  cases mode with
  | pointer =>
    obtain ⟨target, unique, source, live⟩ := Callee.Read.Scoped.Protected.acquire
      held.frame.world held.targetWF held.site held.bounds (frames m.restFT) (frames m.restFS)
    exact ⟨_, _, _, _, target, unique, source,
      .inl (.live .bindResult (acquired_frame programs held live)), keep⟩
  | read =>
    let bind := Source.Frame.letRhs (some "protected") (readPointer (.var "protected"))
    obtain ⟨target, unique, source, live⟩ := Callee.Read.Scoped.Protected.acquire
      held.frame.world held.targetWF held.site held.bounds (bind :: frames m.restFT) (bind :: frames m.restFS)
    exact ⟨_, _, _, _, target, unique, source,
      .inl (.live .bindPointer (acquired_frame programs held live)), keep⟩

private theorem empty_advance {m : Model} {borrow : Reborrow} {reads : Sparse.Place → Prop}
    {child : CallId} {t s : Sparse.State} {e : Source.Expr} (programs : Programs m borrow reads)
    (stage : BeforeRetag borrow child e) (held : EmptyFrame m borrow reads child t s) :
    Advance m borrow reads t s (seq e m.restFT) (seq e m.restFS) := by
  cases stage with
  | bindId =>
    exact planned (bind_id t child) (bind_id s child) (.inl (.empty .dispatch held))
  | dispatch =>
    obtain ⟨_, _, mode, lookupT, lookupS, applyBody⟩ := programs.h
    obtain ⟨atT, atS⟩ := applyBody child
    have target := dispatch_plan (child := child) (s := t) (arg := .val [.callId child]) lookupT
    have source := dispatch_plan (child := child) (s := s) (arg := .val [.callId child]) lookupS
    rw [atT] at target
    rw [atS] at source
    exact planned target source (.inl (.empty (.retagging mode) held))
  | retagging mode => exact retag_advance programs held mode

theorem bind_pointer {program : OpenCall.Program} (s : Sparse.State) (child : CallId)
    (loc : Location) (tag : Sparse.NumericTag) :
    let value : Source.Expr := .val [.pointer loc tag]
    Source.PrimStep (Allocation.Head program)
      (inside child (.letE (some "protected") value (readPointer (.var "protected")))) s
      (inside child (readPointer value)) s [] := by
  have bind := bind_head (program := program) (s := s) (v := .pointer loc tag)
    (binder := some "protected") (body := readPointer (.var "protected"))
  have eq : (readPointer (.var "protected")).bindResult (some "protected") (.val [.pointer loc tag]) =
      readPointer (.val [.pointer loc tag]) := by
    simp [readPointer, Expr.bindResult, Expr.subst.eq_7, Expr.subst.eq_1, Result.toExpr, Expr.subst]
  rw [eq] at bind
  exact Proofs.Semantics.Rust.TreeBorrows.PLDI25.Source.prim_step_fill (resultFrame child) bind

theorem deref_checked {program : OpenCall.Program} (s : Sparse.State)
    (loc : Location) (tag : Sparse.NumericTag) (frames : List Source.Frame) :
    let input := Source.fill frames (.deref (.val [.pointer loc tag]) 1)
    let output := asThread (Source.fill frames (.place (bytePlace loc tag)))
    Scheduled.Step program s input output s ∧
      ∀ {next state}, Scheduled.Step program s input next state → next = output ∧ state = s := by
  have head : Scheduled.Head program (.deref (.val [.pointer loc tag]) 1) s (.place (bytePlace loc tag)) s [] :=
    .inr (.inr .derefPS)
  refine ⟨⟨_, ⟨frames, _, _, rfl, rfl, head⟩, rfl⟩, ?_⟩
  rintro _ state ⟨_, ⟨other, redex, out, input, rfl, actual⟩, rfl⟩
  obtain ⟨rfl, rfl⟩ := Scheduled.focus_unique head actual input
  rcases actual with entry | (cleanup | exit) | load
  · cases entry with
    | entry rule =>
      cases rule with
      | copyBind step => cases step
      | openCall step => cases step; rename_i pureRule; cases pureRule
  · cases cleanup with | headImpure rule _ => cases rule
  · cases exit with | headImpure rule _ => cases rule
  · cases load with
    | copyBind rule => cases rule
    | derefPS => exact ⟨rfl, rfl⟩

theorem deref_pointer {program : OpenCall.Program} (s : Sparse.State) (child : CallId)
    (loc : Location) (tag : Sparse.NumericTag) (rest : Source.Expr) :
    let input := seq (inside child (readPointer (.val [.pointer loc tag]))) rest
    let output : Thread := .inl (seq (inside child (.copy (.place (bytePlace loc tag)))) rest)
    Scheduled.Step program s input output s ∧
      ∀ {next state}, Scheduled.Step program s input next state → next = output ∧ state = s :=
  deref_checked s loc tag [.copy, resultFrame child, .letRhs none rest]

private theorem live_advance {m : Model} {borrow : Reborrow} {reads : Sparse.Place → Prop}
    {child : CallId} {via : Sparse.NumericTag} {t s : Sparse.State} {eT eS : Source.Expr} (programs : Programs m borrow reads)
    (stage : AfterRetag m borrow child via eT eS) (held : LiveFrame m borrow reads child via t s) :
    Advance m borrow reads t s (seq eT m.restFT) (seq eS m.restFS) := by
  cases stage with
  | bindPointer =>
    exact planned (bind_pointer t child borrow.location via) (bind_pointer s child borrow.location via)
      (.inl (.live .deref held))
  | deref =>
    obtain ⟨target, unique⟩ := deref_pointer (program := m.targetProgram) t child borrow.location via m.restFT
    have source := (deref_pointer (program := m.sourceProgram) s child borrow.location via m.restFS).1
    exact ⟨_, _, _, _, target, unique, source, .inl (.live .copy held), fun _ _ => ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩
  | copy =>
    obtain ⟨_, _, rel, target, unique, source⟩ := Callee.Read.Scoped.Protected.copy_byte
      (Callee.Read.Scoped.Protected.live_child_read held.world)
      [resultFrame child, .letRhs none m.restFT] [resultFrame child, .letRhs none m.restFS]
    exact ⟨_, _, _, _, target, unique, source, .inl (.live (.bindingResult (.read rel)) held),
      fun _ _ => ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩
  | @bindingResult v w results =>
    exact planned (bind_value t child v) (bind_value s child w) (.inl (.live (.closing results) held))
  | @closing v w results =>
    obtain ⟨target, unique, source, _, _, _, _⟩ := Callee.Read.Scoped.Protected.close held.world
      [.letRhs none (.val [v]), .letRhs none m.restFT] [.letRhs none (.val [w]), .letRhs none m.restFS]
    exact ⟨_, _, _, _, target, unique, source, .inl (.resuming results (closed_frame programs held)),
      fun _ _ => ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩

theorem advance {m : Model} {borrow : Reborrow} {reads : Sparse.Place → Prop}
    {t s : Slot} {eT eS : Source.Expr} (programs : Programs m borrow reads)
    (phase : Local m borrow reads t s) (runT : t.1 = .inl eT) (runS : s.1 = .inl eS) :
    Advance m borrow reads t.2 s.2 eT eS := by
  cases phase with
  | @dispatch t s held =>
    cases runT
    cases runS
    obtain ⟨_, _, lookupT, lookupS, applyT, applyS⟩ := programs.f
    have target := dispatch_head (s := t) (arg := m.argFT) lookupT
    have source := dispatch_head (s := s) (arg := m.argFS) lookupS
    rw [applyT] at target
    rw [applyS] at source
    exact planned target source (.inl (.opening held))
  | opening held =>
    cases runT
    cases runS
    let context := Source.Frame.letRhs (some "childCall") (callAndClose (.var "childCall"))
    obtain ⟨target, unique, source, opened⟩ := open_frame held
      [context, .letRhs none m.restFT] [context, .letRhs none m.restFS]
    exact ⟨_, _, _, _, target, unique, source, .inl (.empty .bindId opened),
      fun _ _ => ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩
  | empty stage held =>
    cases runT
    cases runS
    exact empty_advance programs stage held
  | live stage held =>
    cases runT
    cases runS
    exact live_advance programs stage held
  | @resuming t s v w values held =>
    cases runT
    cases runS
    exact planned (resume t v) (resume s w) (.inl (.resultValue values held))
  | @resultValue t s v w _ held =>
    cases runT
    cases runS
    obtain ⟨target, unique⟩ := checked [] (bind_head (program := m.targetProgram) (s := t)
      (v := v) (binder := none) (body := m.restFT))
    have source := (checked [] (bind_head (program := m.sourceProgram) (s := s)
      (v := w) (binder := none) (body := m.restFS))).1
    exact ⟨_, _, _, _, target, unique, source, .inr (.copy held), fun _ _ => ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩

theorem source_running {m : Model} {borrow : Reborrow} {reads : Sparse.Place → Prop} {t s : Slot}
    (phase : Local m borrow reads t s) : ∃ eS, s.1 = .inl eS := by
  cases phase <;> exact ⟨_, rfl⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected
