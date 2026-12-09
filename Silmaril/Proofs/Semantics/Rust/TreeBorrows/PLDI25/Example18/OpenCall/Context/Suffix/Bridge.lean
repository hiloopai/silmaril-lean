module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Suffix.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Simulation.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Suffix

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent
open PhaseScheduler (Model Active CleanupPhase PostExit afterFree)
open Source (PrimStep Steps)

theorem trace_of_activation {program : Program} {n : Nat} {first last : Thread}
    {s next : Sparse.State} (run : Concurrent.LocalSteps (Activation.Step program) n first s last next)
    {a : Source.Expr} (input : asThread a = first) :
    ∃ b, asThread b = last ∧ Steps (Entry.Scheduled.Head program) n a s b next := by
  induction run generalizing a with
  | refl => exact ⟨a, input, rfl, rfl⟩
  | @cons e after last state state' final n edge _ ih =>
    have eq : a = e := by
      cases ready : a.toResult with
      | none => simpa [asThread, ready] using input
      | some _ => simp [asThread, ready] at input
    subst a
    obtain ⟨nextExpr, step, nextAt⟩ := (Entry.Scheduled.activation_step_iff ⟨_, _, edge⟩).mpr edge
    obtain ⟨b, atB, run⟩ := ih nextAt.symm
    exact ⟨b, atB, nextExpr, state', step, run⟩

theorem cleanup_return {m : Model} {t s : PhaseScheduler.Slot} {v : Source.Result}
    (phase : CleanupPhase m t s) (done : t.1 = .inr v) :
    v = .val [] ∧ s.1 = .inr (.val []) ∧ PostExit m t.2 s.2 := by
  cases phase with
  | cleanup => cases done
  | published => cases done
  | exit => cases done
  | ended => cases done
  | returned post => cases done; exact ⟨rfl, rfl, post⟩

def cleanup_simulation {m : Model} {rel : ResultRel}
    (zero : m.scalarRel (.integer 0) (.integer 0)) (empty : rel (.val []) (.val [])) :
    Simulation m.targetProgram m.sourceProgram (CleanupWorld m) rel where
  related rank t s := rank = Callee.rank (asThread t.1) ∧
    CleanupPhase m (asThread t.1, t.2) (asThread s.1, s.2)
  state h := ⟨_, _, h.2⟩
  finish := by
    rintro _ ⟨a, t⟩ ⟨b, s⟩ v ⟨_, phase⟩ ready
    obtain ⟨rfl, atB, _⟩ := cleanup_return (v := v) phase (by simp [asThread, ready])
    have eq : b = (.val [] : Source.Expr) := asThread_injective atB
    subst b
    exact ⟨.val [], 0, s, ⟨rfl, rfl⟩, ⟨_, _, phase⟩, empty⟩
  ready := by
    rintro _ ⟨a, t⟩ ⟨b, s⟩ ⟨_, phase⟩ running
    have atA : asThread a = .inl a := by simp [asThread, running]
    obtain ⟨out, next, act⟩ := PhaseScheduler.cleanup_progress zero phase atA
    obtain ⟨c, edge, _⟩ := (Entry.Scheduled.activation_step_iff ⟨out, next, act⟩).mpr act
    exact ⟨(c, next), edge⟩
  advance := by
    rintro _ ⟨a, t⟩ ⟨b, s⟩ ⟨out, next⟩ ⟨rfl, phase⟩ actual
    have running := Entry.Scheduled.running_primitive actual
    have atA : asThread a = .inl a := by simp [asThread, running]
    have progress := PhaseScheduler.cleanup_progress zero phase atA
    have leaf := (Entry.Scheduled.activation_step_iff progress).mp ⟨out, actual, rfl⟩
    obtain ⟨count, peer, nextS, run, rest, rank⟩ := PhaseScheduler.cleanup_match zero phase atA leaf
    obtain ⟨outS, rfl, trace⟩ := trace_of_activation run rfl
    exact ⟨count, _, (outS, nextS), trace, rank, rfl, rest⟩

theorem cleanup_coherent {m : Model} {rel : ResultRel} (zero : m.scalarRel (.integer 0) (.integer 0))
    (empty : rel (.val []) (.val [])) {a b : Source.Expr} {t s : Sparse.State}
    (phase : CleanupPhase m (asThread a, t) (asThread b, s)) :
    Relates m.targetProgram m.sourceProgram (CleanupWorld m) rel (a, t) (b, s) :=
  ⟨_, cleanup_simulation zero empty, rfl, phase⟩

theorem cleanup_at {m : Model} {rel : ResultRel} (zero : m.scalarRel (.integer 0) (.integer 0))
    (empty : rel (.val []) (.val [])) {n : Nat} {a b : Source.Expr} {t s : Sparse.State}
    (phase : CleanupPhase m (asThread a, t) (asThread b, s)) :
    MatchAt m.targetProgram m.sourceProgram (CleanupWorld m) rel n (Callee.rank (asThread a)) a t b s := by
  let sim := cleanup_simulation zero empty
  induction n generalizing a b t s with
  | zero => exact sim.state (t := (a, t)) (s := (b, s)) ⟨rfl, phase⟩
  | succ n ih =>
    have held : sim.related (Callee.rank (asThread a)) (a, t) (b, s) := ⟨rfl, phase⟩
    refine ⟨sim.state held, ?_⟩
    cases ready : a.toResult with
    | some v =>
      obtain ⟨w, count, back, trace, kept, values⟩ := sim.finish held ready
      exact .inl ⟨v, w, count, back, rfl, trace, kept, values⟩
    | none =>
      obtain ⟨⟨out, next⟩, chosen⟩ := sim.ready held ready
      refine .inr ⟨rfl, ⟨out, next, chosen⟩, ?_⟩
      intro a' t' actual
      obtain ⟨count, _, ⟨b', s'⟩, trace, decrease, rfl, phase'⟩ :=
        sim.advance (t' := (a', t')) held actual
      exact ⟨count, _, b', s', trace, decrease, ih phase'⟩

private theorem close_suffixWith (env : List (String × Source.Result)) (cell token : Source.Expr) (target : Bool) :
    close env (suffixWith cell token target) = suffixWith (close env cell) (close env token) target := by
  have subst (x : String) (r : Source.Result) (a b : Source.Expr) :
      (suffixWith a b target).subst x r = suffixWith (a.subst x r) (b.subst x r) target := by
    cases target <;> simp [suffixWith, seq, Expr.subst.eq_13, Expr.subst.eq_11,
      Expr.subst.eq_3, Expr.subst.eq_17, Expr.subst.eq_10, Expr.subst.eq_7, Expr.subst.eq_9]
  induction env generalizing cell token with
  | nil => rfl
  | cons entry rest ih =>
    change close rest ((suffixWith cell token target).subst entry.1 entry.2) = _
    rw [subst]
    exact ih _ _

theorem close_suffix {m : Model} {env : Environment} {t s : Sparse.State}
    (initial : CleanupEntry m env t s) (target : Bool) :
    close (side (if target then Prod.fst else Prod.snd) env) (openSuffix target) =
      OpenCall.afterG m.cell m.call target := by
  unfold openSuffix
  rw [close_suffixWith, close_lookup _ initial.1.cell, close_lookup _ initial.1.token]
  cases target <;> rfl

theorem open_cleanup (m : Model) {rel : ResultRel}
    (zero : m.scalarRel (.integer 0) (.integer 0)) (empty : rel (.val []) (.val [])) :
    OpenFrom m.targetProgram m.sourceProgram (CleanupEntry m) (CleanupWorld m) rel
      (openSuffix true) (openSuffix false) := by
  intro env _ t s initial
  have target : close (side Prod.fst env) (openSuffix true) = m.restGT := close_suffix initial true
  have source : close (side Prod.snd env) (openSuffix false) = m.restGS := close_suffix initial false
  rw [target, source]
  exact ⟨_, fun n => cleanup_at zero empty (CleanupPhase.cleanup initial.2)⟩

theorem cleanup_first_in_frame {m : Model} {rel : ResultRel} {k l : Source.Frame}
    (frame : FrameRule m.targetProgram m.sourceProgram (CleanupWorld m) rel k l)
    (zero : m.scalarRel (.integer 0) (.integer 0)) (empty : rel (.val []) (.val []))
    {t s nextT : Sparse.State} {outT : Source.Expr} (active : Active m t s)
    (actual : PrimStep (Entry.Scheduled.Head m.targetProgram) (k.fill m.restGT) t outT nextT []) :
    ∃ nextS, Steps (Entry.Scheduled.Head m.sourceProgram) 5 (l.fill m.restGS) s (l.fill (afterFree m.call)) nextS ∧
      AtAll m.targetProgram m.sourceProgram (CleanupWorld m) rel outT nextT (l.fill (afterFree m.call)) nextS := by
  have progress := PhaseScheduler.cleanup_progress zero (CleanupPhase.cleanup active) (e := m.restGT) rfl
  have enabled := progress
  obtain ⟨_, _, ready⟩ := enabled
  obtain ⟨_, witness, _⟩ := (Entry.Scheduled.activation_step_iff progress).mpr ready
  obtain ⟨a, step, rfl⟩ := focus_under_frame k witness actual
  have inner := (Entry.Scheduled.activation_step_iff progress).mp ⟨a, step, rfl⟩
  obtain ⟨nextS, trace, phase⟩ := PhaseScheduler.cleanup_first_match zero active inner
  obtain ⟨b, atB, steps⟩ := trace_of_activation trace rfl
  have eq : b = afterFree m.call := asThread_injective atB
  subst b
  exact ⟨nextS, plug_trace l steps, _, fun n => closed_frame_at frame (cleanup_at zero empty (n := n) phase)⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Suffix
