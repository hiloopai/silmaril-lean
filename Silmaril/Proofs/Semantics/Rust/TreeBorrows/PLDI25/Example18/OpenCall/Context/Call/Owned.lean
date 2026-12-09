module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Call.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Call

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context
open Source (PrimStep)
open PhaseScheduler (Model Active)

private theorem body_scheduled {program : Program} {a b : Source.Expr} {t s : Sparse.State}
    (step : PrimStep (Callee.BodyHead program) a t b s []) :
    PrimStep (Entry.Scheduled.Head program) a t b s [] := by
  obtain ⟨k, e, out, input, output, rule⟩ := step
  rcases rule with openCall | rest
  · exact ⟨k, e, out, input, output, .inl (.entry (.openCall openCall))⟩
  · exact ⟨k, e, out, input, output, .inr rest⟩

private theorem body_trace {program : Program} {n : Nat} {a b : Source.Expr} {t s : Sparse.State}
    (run : Source.Steps (Callee.BodyHead program) n a t b s) :
    Source.Steps (Entry.Scheduled.Head program) n a t b s := by
  induction n generalizing a t with
  | zero => exact run
  | succ n ih =>
    obtain ⟨e, state, first, rest⟩ := run
    exact ⟨e, state, body_scheduled first, ih rest⟩

private theorem active_after {m : Model} {t s t' s' : Sparse.State}
    (active : Active m t s)
    (world : Callee.World m.allowed m.scalarRel m.activeView m.owners m.call m.tag
      m.cell.location m.loc .active t' s')
    (kept : PreservesCaller m.activeView m.owners m.loc t s t' s') : Active m t' s' := by
  obtain ⟨owned, cleanup, zero⟩ := preserve_store_premises kept active.owned active.cleanup active.zero
  exact ⟨world, owned, cleanup, zero, active.size⟩

private theorem authorize_body {m : Model} {returns : ResultRel} {sites : Sparse.Place → Prop}
    {a b : Source.Expr} (permitted : ∀ p, sites p → m.allowed p)
    (body : Callee.Body sites m.scalarRel returns a b) :
    Callee.Body m.allowed m.scalarRel returns a b := by
  induction body with
  | ret related => exact .ret related
  | store site related _ ih => exact .store (permitted _ site) related ih
  | targetLet _ ih => exact .targetLet ih
  | sourceLet _ ih => exact .sourceLet ih

private theorem body_at {m : Model} {returns : ResultRel} {world : World} {phase : Permission}
    (frame : ∀ {t s}, world t s → Callee.World m.allowed m.scalarRel m.view m.owners m.call m.tag
      m.cell.location m.loc phase t s)
    (transport : ∀ {t s t' s'}, world t s →
      Callee.World m.allowed m.scalarRel m.view m.owners m.call m.tag m.cell.location m.loc phase t' s' →
      PreservesCaller m.view m.owners m.loc t s t' s' → world t' s')
    {n : Nat} {a b : Source.Expr} {t s : Sparse.State}
    (body : Callee.Body m.allowed m.scalarRel returns a b) (owned : world t s) :
    MatchAt m.targetProgram m.sourceProgram world returns n (Callee.exprRank a) a t b s := by
  induction n generalizing a b t s with
  | zero => exact owned
  | succ n ih =>
    refine ⟨owned, ?_⟩
    cases ready : a.toResult with
    | some v =>
      obtain ⟨count, w, tail, related⟩ := Callee.body_finish (program := m.sourceProgram) (s := s) body ready
      exact .inl ⟨v, w, count, s, rfl, body_trace tail, owned, related⟩
    | none =>
      obtain ⟨out, next, step⟩ := Callee.body_progress (program := m.targetProgram) body (frame owned) ready
      have enabled : Concurrent.Reducible (Activation.Step m.targetProgram) t a :=
        ⟨_, next, Callee.prim_iff.mpr ⟨out, step, rfl⟩⟩
      refine .inr ⟨rfl, ⟨out, next, body_scheduled step⟩, ?_⟩
      intro actual nextT action
      have physical := (Entry.Scheduled.activation_step_iff enabled).mp ⟨actual, action, rfl⟩
      obtain ⟨code, bodyAction, atCode⟩ := Callee.prim_iff.mp physical
      have eq : actual = code := asThread_injective atCode
      subst code
      obtain ⟨count, nextExpr, nextS, trace, residual, framed, kept, smaller⟩ :=
        Callee.body_match_ranked (programS := m.sourceProgram) body (frame owned) bodyAction
      exact ⟨count, _, nextExpr, nextS, body_trace trace, fun _ => smaller, ih residual (transport owned framed kept)⟩

theorem framed_body {m : Model} {returns : ResultRel} {world : World} {phase : Permission}
    (frame : ∀ {t s}, world t s → Callee.World m.allowed m.scalarRel m.view m.owners m.call m.tag
      m.cell.location m.loc phase t s)
    (transport : ∀ {t s t' s'}, world t s →
      Callee.World m.allowed m.scalarRel m.view m.owners m.call m.tag m.cell.location m.loc phase t' s' →
      PreservesCaller m.view m.owners m.loc t s t' s' → world t' s')
    {a b : Source.Expr} (body : Callee.Body m.allowed m.scalarRel returns a b) :
    Closed m.targetProgram m.sourceProgram world returns a b := by
  intro t s held
  exact ⟨_, fun n => body_at frame transport (n := n) body held⟩

theorem certified_body {m : Model} {returns : ResultRel} {sites : Sparse.Place → Prop}
    {entryT entryS : Sparse.State} {a b : Source.Expr} (body : Callee.Body sites m.scalarRel returns a b) :
    Closed m.targetProgram m.sourceProgram (CallOwnership m sites entryT entryS) returns a b := by
  intro t s held
  let activeModel := { m with view := m.activeView }
  exact framed_body (m := activeModel) (world := CallOwnership m sites entryT entryS)
    (fun h => h.active.world)
    (fun h framed kept => ⟨active_after h.active framed kept, h.permitted, Callee.keep_trans h.retained kept⟩)
    (authorize_body held.permitted body) t s held

theorem certified_lookup (m : Model) {args returns : ResultRel}
    (sites : String → Source.Result → Source.Result → Sparse.Place → Prop)
    (entryT entryS : Sparse.State)
    (bodies : ∀ name fnS, m.sourceProgram name = some fnS →
      ∃ fnT, m.targetProgram name = some fnT ∧
        ∀ v w, args v w → Callee.Body (sites name v w) m.scalarRel returns (fnT.apply v) (fnS.apply w)) :
    LookupRel m.targetProgram m.sourceProgram args returns
      (fun name v w => CallOwnership m (sites name v w) entryT entryS) := by
  intro name fnS lookup
  obtain ⟨fnT, atT, related⟩ := bodies name fnS lookup
  exact ⟨fnT, atT, fun v w args => certified_body (related v w args)⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Call
