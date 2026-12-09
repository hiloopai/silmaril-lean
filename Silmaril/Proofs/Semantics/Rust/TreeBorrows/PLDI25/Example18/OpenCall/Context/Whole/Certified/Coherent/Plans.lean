module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Certified.Coherent.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Certified.Coherent

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context (World allocation_step)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Certified
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Certified.Coherent
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent
  (Relates Lookup Resume Config result_pair paired_step target_step source_step bind_edge call_edge frame let_resume call_resume)

theorem pure_closed {target source : Program} {rel : ResultRel} {a b : Source.Expr}
    (plan : PurePlan target source rel a b) (world : World) :
    Context.Coherent.Closed target source world rel a b := by
  induction plan with
  | result seen =>
    intro t s held
    exact result_pair held seen
  | sourceLet r _ ih =>
    intro t s held
    exact source_step held (allocation_step (bind_edge none r _ s)) (ih t s held)
  | targetLet r _ ih =>
    intro t s held
    exact target_step held (bind_edge none r _ t) (ih t s held)
  | @call _ _ _ v w atT atS _ _ ih =>
    intro t s held
    exact paired_step held (call_edge atT v t) (allocation_step (call_edge atS w s)) (ih t s held)
  | bind _ _ ihRhs ihBody =>
    intro t s held
    exact frame (let_resume (fun seen owns => ihBody _ _ seen _ _ owns)) (fun h => h) (ihRhs t s held)

theorem installed_lookup {target source : Program} {rel : ResultRel} {name : String}
    (installed : Installed target source rel name) (world : Source.Result → Source.Result → World) :
    Lookup target source name rel rel world := by
  obtain ⟨fnT, fnS, atT, atS, certify⟩ := installed.bodies
  intro found lookup
  cases atS.symm.trans lookup
  exact ⟨fnT, atT, fun v w values => pure_closed (certify v w values) (world v w)⟩

theorem pure_calls {m : PhaseScheduler.Model} (calls : PureCalls m.targetProgram m.sourceProgram m.resultRel) :
    Certified.Coherent.LocalCalls m := by
  have present {name} (entry : Installed m.targetProgram m.sourceProgram m.resultRel name) :
      ∃ fn, m.sourceProgram name = some fn := by
    obtain ⟨_, fn, _, found, _⟩ := entry.bodies
    exact ⟨fn, found⟩
  exact ⟨present calls.f, present calls.g, installed_lookup calls.f _,
    fun _ _ => installed_lookup calls.g _⟩

/-- The original body grammar also supplies finite plans at the empty-main
footprint. It has no permitted public write site there. -/
theorem pure_of_tables {target source : Program} {rel : ResultRel}
    (tables : CallTables target source EmptyMain.noWrites Eq rel) : PureCalls target source rel := by
  have body {a b : Source.Expr} (proof : Callee.Body EmptyMain.noWrites Eq rel a b) :
      PurePlan target source rel a b := by
    induction proof with
    | ret seen => exact .result seen
    | store permit => exact permit.elim
    | targetLet _ ih => exact .targetLet _ ih
    | sourceLet _ ih => exact .sourceLet _ ih
  have installed (name : String) (which : name = "f" ∨ name = "g")
      (present : ∃ fn, source name = some fn) : Installed target source rel name := by
    obtain ⟨fnS, atS⟩ := present
    obtain ⟨fnT, atT, certify⟩ := tables.related name which fnS atS
    exact ⟨fnT, fnS, atT, atS, fun v w seen => body (certify v w seen)⟩
  exact ⟨installed "f" (.inl rfl) tables.f, installed "g" (.inr rfl) tables.g⟩

private theorem wrapper {target source : Program} {rel : ResultRel} {k l : Source.Frame}
    (certify : Wrapper target source rel k l) (world : World) :
    Resume target source world world rel rel k l := by
  cases certify with
  | letRhs certify =>
    exact let_resume (fun seen owns => pure_closed (certify _ _ seen) world _ _ owns)
  | callR atT atS certify =>
    exact call_resume atT atS (fun seen owns => pure_closed (certify _ _ seen) world _ _ owns)

theorem fill {target source : Program} {world : World} {rel : ResultRel} {k l : List Source.Frame}
    {t s : Config} (wrappers : List.Forall₂ (Wrapper target source rel) k l)
    (hole : Relates target source world rel t s) :
    Relates target source world rel (Source.fill k t.1, t.2) (Source.fill l s.1, s.2) := by
  induction wrappers generalizing t s with
  | nil => exact hole
  | cons certified _ ih => exact ih (frame (wrapper certified world) (fun h => h) hole)

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Certified.Coherent
