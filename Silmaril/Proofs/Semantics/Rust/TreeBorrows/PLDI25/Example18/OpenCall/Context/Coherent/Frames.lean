module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Compose

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall (Program ResultRel Function callExpr)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent

variable {target source : Program} {inner outer : World} {results observe : ResultRel}

private theorem frame_running (k : Source.Frame) (a : Source.Expr) : (k.fill a).toResult = none := by
  cases k <;> rfl

theorem frame {k l : Source.Frame} (resume : Resume target source inner outer results observe k l)
    (includes : ∀ {t s}, inner t s → outer t s) {t s : Config}
    (hole : Relates target source inner results t s) :
    Relates target source outer observe (t.fill k) (s.fill l) := by
  obtain ⟨rank, sim, seed⟩ := hole
  let simulation : Simulation target source outer observe := {
    related := fun r a b =>
      Witness target source outer observe r a b ∨
      ∃ x y, a = x.fill k ∧ b = y.fill l ∧ sim.related r x y
    state := by
      rintro _ _ _ (⟨closed, held⟩ | ⟨a, b, rfl, rfl, held⟩)
      · exact closed.state held
      · exact includes (t := a.2) (s := b.2) (sim.state held)
    finish := by
      rintro _ _ _ _ (⟨closed, held⟩ | ⟨a, _, rfl, rfl, _⟩) done
      · exact closed.finish held done
      · simp [Config.fill, frame_running] at done
    ready := by
      rintro _ _ _ (⟨closed, held⟩ | ⟨a, b, rfl, rfl, held⟩) running
      · exact closed.ready held running
      · cases status : a.1.toResult with
        | none =>
          obtain ⟨next, step⟩ := sim.ready held status
          exact ⟨next.fill k, plug_step k step⟩
        | some v =>
          obtain ⟨w, _, _, _, atReturn, values⟩ := sim.finish held status
          obtain ⟨out, _, next, _, step, _, _⟩ := resume.step values atReturn
          have planned : Source.PrimStep (Entry.Allocation.Head target) (k.fill a.1) a.2 out next [] := by
            rw [expr_of_result status]
            exact step
          exact ⟨(out, next), allocation_step planned⟩
    advance := by
      rintro _ _ _ ⟨out, state⟩ (⟨closed, held⟩ | ⟨a, b, rfl, rfl, held⟩) actual
      · obtain ⟨count, r, next, trace, decrease, later⟩ := closed.advance held actual
        exact ⟨count, r, next, trace, decrease, .inl ⟨closed, later⟩⟩
      · cases status : a.1.toResult with
        | none =>
          obtain ⟨_, ready⟩ := sim.ready held status
          obtain ⟨holeOut, edge, rfl⟩ := focus_under_frame k ready actual
          obtain ⟨count, r, next, trace, smaller, remains⟩ := sim.advance (t' := (holeOut, state)) held edge
          exact ⟨count, r, next.fill l, plug_trace l trace, smaller, .inr ⟨_, _, rfl, rfl, remains⟩⟩
        | some v =>
          obtain ⟨w, count, back, trace, kept, values⟩ := sim.finish held status
          obtain ⟨x, y, next, final, stepT, stepS, r, later⟩ := resume.step values kept
          have planned : Source.PrimStep (Entry.Allocation.Head target) (k.fill a.1) a.2 x next [] := by
            rw [expr_of_result status]
            exact stepT
          have same : (x, next) = (out, state) := Entry.Scheduled.primitive_unique planned actual
          have continuation : Trace source 1 (l.fill w.toExpr, back) (y, final) :=
            ⟨y, final, stepS, rfl, rfl⟩
          exact ⟨count + 1, r, (y, final), trace_append (plug_trace l trace) continuation, nofun, .inl (same ▸ later)⟩ }
  exact ⟨rank, simulation, .inr ⟨t, s, rfl, rfl, seed⟩⟩

theorem bind_edge {program : Program} (binder : Option String) (r : Source.Result)
    (body : Source.Expr) (state : Sparse.State) :
    Source.PrimStep (Entry.Allocation.Head program) (.letE binder r.toExpr body) state
      (body.bindResult binder r) state [] := by
  refine ⟨[], _, _, rfl, rfl, .entry (.openCall (.pure (.letPS ?_)))⟩
  cases r <;> rfl

theorem let_resume {binder : Option String} {k l : Source.Expr}
    (resumeBody : ∀ {v w t s}, results v w → inner t s → Relates target source outer observe
        (k.bindResult binder v, t) (l.bindResult binder w, s)) :
    Resume target source inner outer results observe (.letRhs binder k) (.letRhs binder l) := by
  constructor
  intro v w t s agreed held
  exact ⟨_, _, t, s, bind_edge binder v k t, allocation_step (bind_edge binder w l s), resumeBody agreed held⟩

theorem call_edge {program : Program} {name : String} {fn : Function}
    (found : program name = some fn) (arg : Source.Result) (s : Sparse.State) :
    Source.PrimStep (Entry.Allocation.Head program) (callExpr name arg) s (fn.apply arg) s [] :=
  ⟨[], _, _, rfl, rfl, .entry (.openCall (.pure (.callPS found)))⟩

theorem call_resume {name : String} {fnT fnS : Function}
    (atT : target name = some fnT) (atS : source name = some fnS)
    (resumeBody : ∀ {v w t s}, results v w → inner t s → Relates target source outer observe (fnT.apply v, t) (fnS.apply w, s)) :
    Resume target source inner outer results observe
      (.callR (.val [.function name])) (.callR (.val [.function name])) := by
  constructor
  intro v w t s agreed held
  exact ⟨_, _, t, s, call_edge atT v t, allocation_step (call_edge atS w s), resumeBody agreed held⟩

theorem lookup {args : ResultRel} {name : String} {fnS : Function}
    {bodyWorld : Source.Result → Source.Result → World}
    (contract : Lookup target source name args results bodyWorld) (found : source name = some fnS)
    {v w : Source.Result} (agreed : args v w) :
    Coherent.Closed target source (bodyWorld v w) results (callExpr name v) (callExpr name w) := by
  obtain ⟨fnT, atT, bodies⟩ := contract fnS found
  intro t s held
  exact paired_step held (call_edge atT v t) (allocation_step (call_edge found w s)) (bodies v w agreed t s held)

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent
