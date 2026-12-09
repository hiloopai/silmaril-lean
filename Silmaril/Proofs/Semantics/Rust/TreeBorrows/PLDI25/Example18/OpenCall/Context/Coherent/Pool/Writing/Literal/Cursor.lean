module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Writing.Literal.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Writing.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Effect.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Suffix.Bridge
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Writing.Components

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Writing.Literal

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall (overwrite)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context (allocation_step asThread_injective)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Writing
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Writing.Literal
open _root_.Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler (Model Slot PhaseUsing entryT entryS)
open _root_.Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer (Separate Policy Keeps)
open _root_.Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry

variable {m : Model} {p : Sparse.Place} {v w : Sparse.Scalar}

theorem cursor_frame (sep : Separate m p) (values : m.scalarRel v w)
    {a b : Thread} {t s t' s' : Sparse.State} (held : Permits p t s)
    (cursor : Cursor m (a, t) (b, s)) (effect : Effect p v w t s t' s') :
    Cursor m (a, t') (b, s') := by
  cases cursor with
  | running phase => exact .running (phase_frame sep values held phase effect)
  | entry runT runS endpoint =>
    cases effect with
    | pure => exact .entry runT runS endpoint
    | store =>
      obtain ⟨_, oldT⟩ := held.1.allocated
      obtain ⟨_, oldS⟩ := held.2.allocated
      obtain ⟨runT', keepT⟩ :=
        Interleaved.transport (v := v) sep.protectedBlock sep.pointerBlock oldT runT
      obtain ⟨runS', keepS⟩ :=
        Interleaved.transport (v := w) sep.protectedBlock sep.pointerBlock oldS runS
      have final : PhaseUsing m (Installed m)
          (entryT m (overwrite _ p.location v)) (entryS m (overwrite _ p.location w)) :=
        Example18.PhaseScheduler.Peer.overwrite_phase sep values
          (keepT.heap.trans oldT) (keepS.heap.trans oldS) endpoint
      exact .entry runT' runS' final

private theorem entry_primitive {program : OpenCall.Program} {ref localBlock : Block}
    {a b : Source.Expr} {s s' : Sparse.State}
    (edge : Source.PrimStep (Interleaved.Head program ref localBlock) a s b s' []) :
    Source.PrimStep (Entry.Allocation.Head program) a s b s' [] := by
  obtain ⟨frames, _, _, input, output, rule, _⟩ := edge
  exact ⟨frames, _, _, input, output, rule⟩

private theorem post_ready (calls : Calls m) {a b : Slot} {e : Source.Expr}
    (phase : PhaseUsing m (Installed m) a b) (atA : a.1 = .inl e) :
    Concurrent.Reducible (Activation.Step m.targetProgram) a.2 e := by
  apply PhaseScheduler.phase_progress_using calls.zero phase atA
  intro _ _ _ _ _ _ _ _ pending world
  exact Callee.installed_progress pending world

theorem ready (calls : Calls m) {a b : Source.Expr} {t s : Sparse.State}
    (cursor : Cursor m (asThread a, t) (asThread b, s)) (running : a.toResult = none) :
    ∃ out, Edge m.targetProgram (a, t) out := by
  have atA : asThread a = .inl a := by simp [asThread, running]
  cases cursor with
  | running phase =>
    have progress := post_ready calls phase atA
    have enabled := progress
    obtain ⟨_, next, step⟩ := enabled
    obtain ⟨c, edge, _⟩ := (Scheduled.activation_step_iff progress).mpr step
    exact ⟨(c, next), edge⟩
  | entry runT _ _ =>
    rw [atA] at runT
    cases runT with
    | @advance _ _ out _ next _ edge _ => exact ⟨(out, next), allocation_step (entry_primitive edge)⟩

private theorem prefix_done {program : OpenCall.Program} {ref block : Block} {a b : Slot}
    (run : Interleaved.Prefix program ref block 0 a b) : a = b := by
  cases run
  rfl

private theorem entry_match {n : Nat} {a b : Source.Expr} {t s : Sparse.State}
    {out : Source.Expr} {t' endT endS : Sparse.State}
    (policy : Policy m p) (permits : Permits p t s)
    (runT : Interleaved.Prefix m.targetProgram m.loc.1 m.cell.location.1 (n + 1)
      (asThread a, t) (entryT m endT))
    (runS : Interleaved.Prefix m.sourceProgram m.loc.1 m.cell.location.1 (n + 1)
      (asThread b, s) (entryS m endS))
    (final : PhaseUsing m (Installed m) (entryT m endT) (entryS m endS))
    (actual : Edge m.targetProgram (a, t) (out, t')) :
    ∃ c s', Edge m.sourceProgram (b, s) (c, s') ∧
      Cursor m (asThread out, t') (asThread c, s') ∧ Keeps p t t' ∧ Keeps p s s' := by
  have atA : asThread a = .inl a := by simp [asThread, Scheduled.running_primitive actual]
  obtain ⟨tailT, keepT, _⟩ :=
    Interleaved.advance policy.protectedBlock policy.pointerBlock permits.1 runT atA ⟨out, actual, rfl⟩
  have atB : asThread b = .inl b := by
    cases hb : b.toResult with
    | none => simp [asThread, hb]
    | some result =>
      have asResult : asThread b = .inr result := by simp [asThread, hb]
      rw [asResult] at runS
      cases runS
  rw [atB] at runS
  cases runS with
  | @advance _ _ c _ s' _ source tailS =>
    have edge := allocation_step (entry_primitive source)
    obtain ⟨_, keepS, _⟩ :=
      Interleaved.advance policy.protectedBlock policy.pointerBlock permits.2
        (.advance source tailS) rfl ⟨_, edge, rfl⟩
    have next : Cursor m (asThread out, t') (asThread c, s') := by
      cases n with
      | zero =>
        have atEndT := prefix_done tailT
        have atEndS := prefix_done tailS
        exact atEndT.symm ▸ atEndS.symm ▸ Cursor.running final
      | succ n => exact .entry tailT tailS final
    exact ⟨_, _, edge, next, keepT, keepS⟩

theorem advance (policy : Policy m p) (calls : Calls m)
    {r : Nat} {t s next : Config} (held : CallerRel m p r t s) (actual : Edge m.targetProgram t next) :
    ∃ n r' back, Trace m.sourceProgram n s back ∧ (n = 0 → r' < r) ∧ CallerRel m p r' next back ∧
      (Keeps p t.2 next.2 ∧ Keeps p s.2 back.2) := by
  obtain ⟨a, t⟩ := t
  obtain ⟨b, s⟩ := s
  obtain ⟨out, t'⟩ := next
  obtain ⟨rfl, permits, cursor⟩ := held
  cases cursor with
  | entry entryT entryS endpoint =>
    obtain ⟨c, s', edge, next, keepT, keepS⟩ :=
      entry_match policy permits entryT entryS endpoint actual
    have kept := And.intro keepT keepS
    exact ⟨1, _, (c, s'), ⟨c, s', edge, rfl, rfl⟩, nofun,
      ⟨rfl, kept_permits permits kept, next⟩, kept⟩
  | running phase =>
    have running := Scheduled.running_primitive actual
    have atA : asThread a = .inl a := by simp [asThread, running]
    have progress := post_ready calls phase atA
    have leaf := (Scheduled.activation_step_iff progress).mp ⟨out, actual, rfl⟩
    obtain ⟨count, peer, nextS, run, rest, bound, frame⟩ :=
      PhaseScheduler.phase_step_effect_using phase atA calls.outside calls.zero calls.g
        (fun _ _ pending world step => Callee.installed_step_effect pending world step) leaf
    have kept := frame p policy permits.1.unprotected permits.2.unprotected
    obtain ⟨outS, rfl, trace⟩ := Suffix.trace_of_activation run rfl
    exact ⟨count, _, (outS, nextS), trace, bound, ⟨rfl, kept_permits permits kept, .running rest⟩, kept⟩

theorem source_result {r : Nat} {t s : Config} {v : Source.Result}
    (held : CallerRel m p r t s) (done : t.1.toResult = some v) :
    v = .val [] ∧ s.1 = (.val [] : Source.Expr) := by
  obtain ⟨_, _, cursor⟩ := held
  have atT : asThread t.1 = .inr v := by simp [asThread, done]
  cases cursor with
  | entry run _ _ =>
    rw [atT] at run
    cases run
  | running phase =>
    obtain ⟨result, atS, _⟩ := PhaseScheduler.return_inv phase atT
    exact ⟨result, asThread_injective atS⟩

theorem finish {r : Nat} {t s : Config} {v : Source.Result}
    (held : CallerRel m p r t s) (done : t.1.toResult = some v) :
    ∃ n w back, Trace m.sourceProgram n s (w.toExpr, back) ∧ CallerWorld m p t.2 back ∧ v = w ∧
      (Keeps p t.2 t.2 ∧ Keeps p s.2 back) := by
  obtain ⟨rfl, eq⟩ := source_result held done
  exact ⟨0, .val [], s.2, ⟨eq, rfl⟩, ⟨held.2.1, _, _, held.2.2⟩, rfl,
    ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Writing.Literal
