module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Certified.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Call.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Certified

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Certified

private theorem result_ready (r : Source.Result) : r.toExpr.toResult = some r := by
  cases r <;> rfl

private theorem discard {table : Program} (r : Source.Result) (body : Source.Expr) (s : Sparse.State) :
    Source.PrimStep (Entry.Allocation.Head table) (seq r.toExpr body) s body s [] :=
  ⟨[], _, _, rfl, rfl, .entry (.openCall (.pure (.letPS (result_ready r))))⟩

private theorem source_let {target source : Program} {world : World} {results : ResultRel}
    {a b : Source.Expr} {t s : Sparse.State} (r : Source.Result) (held : world t s)
    (sim : AtAll target source world results a t b s) :
    AtAll target source world results a t (seq r.toExpr b) s := by
  obtain ⟨rank, atBudget⟩ := sim
  have edge := allocation_step (discard (table := source) r b s)
  refine ⟨rank, fun n => ?_⟩
  cases n with
  | zero => exact held
  | succ n =>
    rcases (atBudget (n + 1)).2 with returned | moving
    · obtain ⟨v, w, count, next, atResult, trace, kept, seen⟩ := returned
      exact ⟨held, .inl ⟨v, w, count + 1, next, atResult, ⟨b, s, edge, trace⟩, kept, seen⟩⟩
    · refine ⟨held, .inr ⟨moving.1, moving.2.1, ?_⟩⟩
      intro out next actual
      obtain ⟨count, rank', final, finalState, trace, _, later⟩ := moving.2.2 actual
      exact ⟨count + 1, rank', final, finalState, ⟨b, s, edge, trace⟩, nofun, later⟩

private theorem target_let {target source : Program} {world : World} {results : ResultRel}
    {a b : Source.Expr} {t s : Sparse.State} (r : Source.Result) (held : world t s)
    (sim : AtAll target source world results a t b s) :
    AtAll target source world results (seq r.toExpr a) t b s := by
  obtain ⟨rank, atBudget⟩ := sim
  have edge := discard (table := target) r a t
  refine ⟨rank + 1, fun n => ?_⟩
  cases n with
  | zero => exact held
  | succ n =>
    have step := allocation_step edge
    refine ⟨held, .inr ⟨Entry.Scheduled.running_primitive step, ⟨a, t, step⟩, ?_⟩⟩
    intro out next actual
    cases Entry.Scheduled.primitive_unique edge actual
    exact ⟨0, rank, b, s, ⟨rfl, rfl⟩, fun _ => Nat.lt_succ_self _, atBudget n⟩

theorem pure_closed {target source : Program} {results : ResultRel} {a b : Source.Expr}
    (plan : PurePlan target source results a b) (world : World) :
    Closed target source world results a b := by
  induction plan with
  | @result v w values =>
    intro t s held
    refine ⟨0, fun n => ?_⟩
    cases n with
    | zero => exact held
    | succ n =>
      exact ⟨held, .inl ⟨v, w, 0, s, result_ready v, ⟨rfl, rfl⟩, held, values⟩⟩
  | sourceLet r _ ih =>
    intro t s held
    exact source_let r held (ih t s held)
  | targetLet r _ ih =>
    intro t s held
    exact target_let r held (ih t s held)
  | @call name fnT fnS v w atT atS _ _ ih =>
    let selected : ResultRel := fun x y => x = v ∧ y = w
    have contract : LookupRelAt target source name selected results (fun _ _ => world) := by
      intro found lookup
      cases atS.symm.trans lookup
      refine ⟨fnT, atT, ?_⟩
      rintro _ _ ⟨rfl, rfl⟩
      exact ih
    exact lookup_call_at contract atS (show selected v w from ⟨rfl, rfl⟩)
  | bind _ _ ihRhs ihBody =>
    intro t s held
    obtain ⟨rank, atBudget⟩ := ihRhs t s held
    exact ⟨rank, fun n => closed_frame_at (let_frame (fun values => ihBody _ _ values)) (atBudget n)⟩

theorem installed_lookup {target source : Program} {results : ResultRel} {name : String}
    (installed : Installed target source results name) (world : Source.Result → Source.Result → World) :
    LookupRelAt target source name results results world := by
  obtain ⟨fnT, fnS, atT, atS, certify⟩ := installed.bodies
  intro found lookup
  cases atS.symm.trans lookup
  exact ⟨fnT, atT, fun v w values => pure_closed (certify v w values) (world v w)⟩

theorem pure_calls {m : PhaseScheduler.Model} (calls : PureCalls m.targetProgram m.sourceProgram m.resultRel) :
    LocalCalls m := by
  have installed {name} (entry : Installed m.targetProgram m.sourceProgram m.resultRel name) :
      ∃ fn, m.sourceProgram name = some fn := by
    obtain ⟨_, fn, _, found, _⟩ := entry.bodies
    exact ⟨fn, found⟩
  exact ⟨installed calls.f, installed calls.g, installed_lookup calls.f _,
    fun _ _ => installed_lookup calls.g _⟩

private theorem frame {target source : Program} {results : ResultRel} {k l : Source.Frame}
    (wrapper : Wrapper target source results k l) (world : World) :
    FrameRule target source world results k l := by
  cases wrapper with
  | letRhs certify => exact let_frame (fun values => pure_closed (certify _ _ values) world)
  | callR atT atS certify => exact call_frame atT atS (fun values => pure_closed (certify _ _ values) world)

theorem fill {target source : Program} {results : ResultRel} {world : World}
    {a b : Source.Expr} {k l : List Source.Frame} {t s : Sparse.State}
    (wrappers : List.Forall₂ (Wrapper target source results) k l)
    (hole : AtAll target source world results a t b s) :
    AtAll target source world results (Source.fill k a) t (Source.fill l b) s := by
  have compatible : List.Forall₂ (FrameRule target source world results) k l := by
    induction wrappers with
    | nil => exact .nil
    | cons inner _ rest => exact .cons (frame inner world) rest
  obtain ⟨rank, atBudget⟩ := hole
  exact ⟨rank, fun n => closed_fill compatible (atBudget n)⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Certified
