module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Resumed.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.World
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Steps
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Steps
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.ChildRead
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Steps
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Source

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Resumed

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Example18.Entry
open Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected (Before EmptyFrame LiveFrame Ready Reborrow)
open Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Resumed
open Callee.Read.Scoped (closed)
open Callee.Read.Scoped.Protected (redex bytePlace closeThenCopy)
open OpenCall (seq callExpr)
open PhaseScheduler (Model Slot)
open Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped (checked)
open Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body (dispatch_head bind_head)

theorem bind_id {program : OpenCall.Program} (s : Sparse.State) (path : Path) (borrow : Reborrow) (child : CallId) :
    Source.PrimStep (Allocation.Head program)
      (.letE (some "childCall") (.val [.callId child]) (beforeChild path borrow)) s
      (callAndRead path borrow (.val [.callId child]) (callExpr "h" (.val [.callId child]))) s [] := by
  have eq : (beforeChild path borrow).bindResult (some "childCall") (.val [.callId child]) =
      callAndRead path borrow (.val [.callId child]) (callExpr "h" (.val [.callId child])) := by
    cases path <;> simp [Expr.bindResult, beforeChild, callAndRead, withPointer, Path.operand, withPlace, seq,
      callExpr, Expr.subst.eq_13, Expr.subst.eq_2, Expr.subst.eq_3, Expr.subst.eq_17, Expr.subst.eq_9,
      Expr.subst.eq_7, Expr.subst.eq_1, Result.toExpr]
  rw [← eq]
  exact ⟨[], _, _, rfl, rfl, .entry (.copyBind (.bind (r := .val [.callId child]) rfl))⟩

theorem bind_pointer {program : OpenCall.Program} (s : Sparse.State) (path : Path) (borrow : Reborrow)
    (child : CallId) (via : Sparse.NumericTag) :
    Source.PrimStep (Allocation.Head program)
      (callAndRead path borrow (.val [.callId child]) (.val [.pointer borrow.location via])) s
      (withPointer (.val [.callId child]) (.val [.pointer borrow.location (path.tag borrow via)])) s [] := by
  have eq : (withPointer (.val [.callId child]) (path.operand borrow)).bindResult
      (some "resumedPointer") (.val [.pointer borrow.location via]) =
      withPointer (.val [.callId child]) (.val [.pointer borrow.location (path.tag borrow via)]) := by
    cases path <;> simp [withPointer, Path.operand, Path.tag, withPlace, seq, Expr.bindResult,
      Expr.subst.eq_13, Expr.subst.eq_7, Expr.subst.eq_17, Expr.subst.eq_3, Expr.subst.eq_9,
      Expr.subst.eq_1, Result.toExpr]
  rw [← eq]
  exact bind_head

theorem bind_place {program : OpenCall.Program} (s : Sparse.State) (borrow : Reborrow)
    (child : CallId) (tag : Sparse.NumericTag) :
    Source.PrimStep (Allocation.Head program)
      (.letE (some "resumedPlace") (.place (bytePlace borrow.location tag))
        (withPlace (.val [.callId child]) (.var "resumedPlace"))) s (closeThenCopy child borrow.location tag) s [] := by
  have eq : (withPlace (.val [.callId child]) (.var "resumedPlace")).bindResult
      (some "resumedPlace") (.place (bytePlace borrow.location tag)) = closeThenCopy child borrow.location tag := by
    simp [withPlace, closeThenCopy, seq, Expr.bindResult, Expr.subst.eq_13, Expr.subst.eq_3,
      Expr.subst.eq_17, Expr.subst.eq_9, Expr.subst.eq_1, Result.toExpr]
  rw [← eq]
  exact ⟨[], _, _, rfl, rfl, .entry (.copyBind (.bind (r := .place (bytePlace borrow.location tag)) rfl))⟩

theorem discard_poison {program : OpenCall.Program} (s : Sparse.State) (borrow : Reborrow)
    (tag : Sparse.NumericTag) :
    Source.PrimStep (Allocation.Head program) (seq (.val [.poison]) (copy borrow tag)) s (copy borrow tag) s [] :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected.discard_close_poison s borrow.location tag

private theorem pure {m : Model} {path : Path} {borrow : Reborrow} {reads : Sparse.Place → Prop}
    {t s : Sparse.State} {eT eS a b : Source.Expr}
    (target : Source.PrimStep (Allocation.Head m.targetProgram) eT t a t [])
    (source : Source.PrimStep (Allocation.Head m.sourceProgram) eS s b s [])
    (after : Phase m path borrow reads (.inl (seq a m.restFT), t) (.inl (seq b m.restFS), s)) :
    Advance m path borrow reads t s (seq eT m.restFT) (seq eS m.restFS) :=
  let ⟨stepT, unique⟩ := checked [.letRhs none m.restFT] target
  let stepS := (checked [.letRhs none m.restFS] source).1
  ⟨_, _, _, _, stepT, unique, stepS, after, fun _ _ => ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩

private def resultFrame (path : Path) (borrow : Reborrow) (child : CallId) : Source.Frame :=
  .letRhs (some "resumedPointer") (withPointer (.val [.callId child]) (path.operand borrow))

private theorem empty_advance {m : Model} {path : Path} {borrow : Reborrow} {reads : Sparse.Place → Prop}
    {child : CallId} {t s : Sparse.State} {e : Source.Expr} (programs : Programs m path borrow reads)
    (phase : BeforeRetag path borrow child e) (held : EmptyFrame m borrow reads child t s) :
    Advance m path borrow reads t s (seq e m.restFT) (seq e m.restFS) := by
  cases phase with
  | bindId => exact pure (bind_id t path borrow child) (bind_id s path borrow child) (.inl (.empty .dispatch held))
  | dispatch =>
    obtain ⟨_, _, lookupT, lookupS, bodies⟩ := programs.h
    obtain ⟨bodyT, bodyS⟩ := bodies child
    let under : Source.PrimStep (Allocation.Head m.targetProgram) _ t _ t [] :=
      Proofs.Semantics.Rust.TreeBorrows.PLDI25.Source.prim_step_fill (resultFrame path borrow child)
        (dispatch_head (arg := .val [.callId child]) lookupT)
    let underS : Source.PrimStep (Allocation.Head m.sourceProgram) _ s _ s [] :=
      Proofs.Semantics.Rust.TreeBorrows.PLDI25.Source.prim_step_fill (resultFrame path borrow child)
        (dispatch_head (arg := .val [.callId child]) lookupS)
    rw [bodyT] at under
    rw [bodyS] at underS
    exact pure under underS (.inl (.empty .retag held))
  | retag =>
    let frame := resultFrame path borrow child
    obtain ⟨target, unique, source, live⟩ := Callee.Read.Scoped.Protected.acquire
      held.frame.world held.targetWF held.site held.bounds [frame, .letRhs none m.restFT] [frame, .letRhs none m.restFS]
    refine ⟨_, _, _, _, target, unique, source, .inl (.live .bindPtr (acquired_frame_for programs.readSite held live)), ?_⟩
    intro p apart
    exact ⟨⟨rfl, by simp [retagRoot, replaceBlock, apart]⟩, ⟨rfl, by simp [retagRoot, replaceBlock, apart]⟩⟩

private theorem live_advance {m : Model} {path : Path} {borrow : Reborrow} {reads : Sparse.Place → Prop}
    {child : CallId} {via : Sparse.NumericTag} {t s : Sparse.State} {e : Source.Expr}
    (programs : Programs m path borrow reads) (phase : BeforeClose path borrow child via e)
    (held : LiveFrame m borrow reads child via t s) :
    Advance m path borrow reads t s (seq e m.restFT) (seq e m.restFS) := by
  let tag := path.tag borrow via
  cases phase with
  | bindPtr =>
    exact pure (bind_pointer t path borrow child via) (bind_pointer s path borrow child via)
      (.inl (.live .deref held))
  | deref =>
    let frame := Source.Frame.letRhs (some "resumedPlace") (withPlace (.val [.callId child]) (.var "resumedPlace"))
    obtain ⟨target, unique⟩ := deref_checked (program := m.targetProgram) t borrow.location tag
      [frame, .letRhs none m.restFT]
    have source := (deref_checked (program := m.sourceProgram) s borrow.location tag [frame, .letRhs none m.restFS]).1
    exact ⟨_, _, _, _, target, unique, source, .inl (.live .bindPlace held),
      fun _ _ => ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩
  | bindPlace =>
    exact pure (bind_place t borrow child tag) (bind_place s borrow child tag) (.inl (.live .close held))
  | close =>
    let frame := Source.Frame.letRhs none (copy borrow tag)
    obtain ⟨target, unique, source, _, _, _, released⟩ := Callee.Read.Scoped.Protected.close held.world
      [frame, .letRhs none m.restFT] [frame, .letRhs none m.restFS]
    have pathOK : tag = borrow.old ∨ tag = via := by
      cases path
      · exact .inl rfl
      · exact .inr rfl
    have read := Callee.Read.Scoped.Protected.resumed_read held.world pathOK
    exact ⟨_, _, _, _, target, unique, source, .inl (.resumed .discard ⟨closed_frame_for programs.readSite held, read, released⟩),
      fun _ _ => ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩

theorem advance {m : Model} {path : Path} {borrow : Reborrow} {reads : Sparse.Place → Prop}
    {t s : Slot} {eT eS : Source.Expr} (programs : Programs m path borrow reads)
    (phase : Local m path borrow reads t s) (runT : t.1 = .inl eT) (runS : s.1 = .inl eS) :
    Advance m path borrow reads t.2 s.2 eT eS := by
  cases phase with
  | @dispatch t s held =>
    cases runT
    cases runS
    obtain ⟨_, _, lookupT, lookupS, bodyT, bodyS⟩ := programs.f
    have target := dispatch_head (s := t) (arg := m.argFT) lookupT
    have source := dispatch_head (s := s) (arg := m.argFS) lookupS
    rw [bodyT] at target
    rw [bodyS] at source
    exact pure target source (.inl (.opening held))
  | opening held =>
    cases runT
    cases runS
    let frame := Source.Frame.letRhs (some "childCall") (beforeChild path borrow)
    obtain ⟨target, unique, source, opened⟩ := open_frame held [frame, .letRhs none m.restFT] [frame, .letRhs none m.restFS]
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
  | @resumed child via _ t s stage held =>
    cases runT
    cases runS
    cases stage with
    | discard =>
      exact pure (discard_poison t borrow (path.tag borrow via)) (discard_poison s borrow (path.tag borrow via))
        (.inl (.resumed .copy held))
    | copy =>
      obtain ⟨_, _, rel, target, unique, source⟩ := Callee.Read.Scoped.Protected.copy_byte held.byte
        [.letRhs none m.restFT] [.letRhs none m.restFS]
      exact ⟨_, _, _, _, target, unique, source, .inl (.result rel held.parent), fun _ _ => ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩
  | @result v w t s rel held =>
    cases runT
    cases runS
    obtain ⟨target, unique⟩ := checked [] (bind_head (program := m.targetProgram) (s := t)
      (v := v) (binder := none) (body := m.restFT))
    have source := (checked [] (bind_head (program := m.sourceProgram) (s := s)
      (v := w) (binder := none) (body := m.restFS))).1
    exact ⟨_, _, _, _, target, unique, source, .inr (.copy held), fun _ _ => ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩

theorem source_running {m : Model} {path : Path} {borrow : Reborrow} {reads : Sparse.Place → Prop} {t s : Slot}
    (phase : Local m path borrow reads t s) : ∃ eS, s.1 = .inl eS := by
  cases phase <;> exact ⟨_, rfl⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Resumed
