module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Allocation.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Cycle

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall (Program Function seq callExpr)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent
open Entry.Allocation (cell withCell Head)

@[expose] def place : Sparse.Place := cell Sparse.empty 1

private def memory (v : Int) : Sparse.State := withCell Sparse.empty 1 (.integer v)
private def call (name : String) : Source.Expr := callExpr name (.place place)
private def store (v : Int) : Source.Expr := .write (.place place) (.val [.integer v])
private def writeSix : Source.Expr := seq (store 6) (call "h")
private def writeFive : Source.Expr := seq (store 5) (call "g")

private def bodyG (target : Bool) : Source.Expr :=
  if target then seq (.val []) writeSix else writeSix

private def writeAndCall (value : Int) (name : String) : Source.Expr :=
  seq (.write (.var "p") (.val [.integer value])) (.call (.val [.function name]) (.var "p"))

private def fnG (target : Bool) : Function :=
  ⟨"p", if target then seq (.val []) (writeAndCall 6 "h") else writeAndCall 6 "h"⟩
private def fnH : Function := ⟨"p", writeAndCall 5 "g"⟩

def program (target : Bool) : Program
  | "g" => some (fnG target)
  | "h" => some fnH
  | _ => none

def initial : Config := (call "g", memory 5)

private theorem g_apply (target : Bool) : (fnG target).apply (.place place) = bodyG target := by
  cases target <;> simp [fnG, bodyG, writeAndCall, writeSix, call, callExpr, store, seq, OpenCall.Function.apply,
    Expr.subst.eq_1, Expr.subst.eq_2, Expr.subst.eq_10, Expr.subst.eq_13, Expr.subst.eq_17, Result.toExpr]

private theorem h_apply : fnH.apply (.place place) = writeFive := by
  simp [fnH, writeAndCall, writeFive, call, callExpr, store, seq, OpenCall.Function.apply,
    Expr.subst.eq_1, Expr.subst.eq_2, Expr.subst.eq_10, Expr.subst.eq_13, Expr.subst.eq_17, Result.toExpr]

private theorem dispatch_g (target : Bool) :
    Source.PrimStep (Head (program target)) (call "g") (memory 5) (bodyG target) (memory 5) [] :=
  ⟨[], _, _, rfl, (g_apply target).symm, .entry (.openCall (.pure (.callPS (name := "g")
    (fn := fnG target) (arg := .place place) rfl)))⟩

private theorem dispatch_h (target : Bool) :
    Source.PrimStep (Head (program target)) (call "h") (memory 6) writeFive (memory 6) [] :=
  ⟨[], _, _, rfl, h_apply.symm, .entry (.openCall (.pure (.callPS (name := "h")
    (fn := fnH) (arg := .place place) rfl)))⟩

private theorem let_step (table : Program) (v : Sparse.Value) (rest : Source.Expr) (s : Sparse.State) :
    Source.PrimStep (Head table) (seq (.val v) rest) s rest s [] :=
  ⟨[], _, _, rfl, rfl, .entry (.copyBind (.bind (rfl : (.val v : Source.Expr).toResult = some (.val v))))⟩

private theorem write_step (table : Program) (old value : Int) (rest : Source.Expr) :
    Source.PrimStep (Head table) (seq (store value) rest) (memory old)
      (seq (.val [.poison]) rest) (memory value) [] :=
  ⟨[.letRhs none rest], _, _, rfl, rfl, Entry.Allocation.write_cell (.integer old) (.integer value)⟩

private inductive Phase where
  | callG | administrative | storeSix | bindSix | callH | storeFive | bindFive

private def Phase.next : Phase → Phase
  | .callG => .administrative
  | .administrative => .storeSix
  | .storeSix => .bindSix
  | .bindSix => .callH
  | .callH => .storeFive
  | .storeFive => .bindFive
  | .bindFive => .callG

private def Phase.config (target : Bool) : Phase → Config
  | .callG => initial
  | .administrative => (bodyG target, memory 5)
  | .storeSix => (writeSix, memory 5)
  | .bindSix => (seq (.val [.poison]) (call "h"), memory 6)
  | .callH => (call "h", memory 6)
  | .storeFive => (writeFive, memory 6)
  | .bindFive => (seq (.val [.poison]) (call "g"), memory 5)

private def Phase.rank : Phase → Nat
  | .administrative => 1
  | _ => 0

private def Phase.sourceCount : Phase → Nat
  | .administrative => 0
  | _ => 1

private theorem target_edge (phase : Phase) :
    Source.PrimStep (Head (program true)) (phase.config true).1 (phase.config true).2
      (phase.next.config true).1 (phase.next.config true).2 [] := by
  cases phase with
  | callG => exact dispatch_g true
  | administrative => exact let_step _ [] _ _
  | storeSix => exact write_step _ 5 6 _
  | bindSix => exact let_step _ [.poison] _ _
  | callH => exact dispatch_h true
  | storeFive => exact write_step _ 6 5 _
  | bindFive => exact let_step _ [.poison] _ _

private theorem source_trace (phase : Phase) :
    Trace (program false) phase.sourceCount (phase.config false) (phase.next.config false) := by
  cases phase with
  | callG => exact ⟨_, _, allocation_step (dispatch_g false), rfl, rfl⟩
  | administrative => exact ⟨rfl, rfl⟩
  | storeSix => exact ⟨_, _, allocation_step (write_step _ 5 6 _), rfl, rfl⟩
  | bindSix => exact ⟨_, _, allocation_step (let_step _ [.poison] _ _), rfl, rfl⟩
  | callH => exact ⟨_, _, allocation_step (dispatch_h false), rfl, rfl⟩
  | storeFive => exact ⟨_, _, allocation_step (write_step _ 6 5 _), rfl, rfl⟩
  | bindFive => exact ⟨_, _, allocation_step (let_step _ [.poison] _ _), rfl, rfl⟩

def simulation : Simulation (program true) (program false) Eq Eq where
  related rank t s := ∃ p : Phase, rank = p.rank ∧ t = p.config true ∧ s = p.config false
  state := by
    rintro _ _ _ ⟨p, rfl, rfl, rfl⟩
    cases p <;> rfl
  finish := by
    rintro _ _ _ _ ⟨p, rfl, rfl, rfl⟩ returned
    have running := Entry.Scheduled.running_primitive (allocation_step (target_edge p))
    simp [running] at returned
  ready := by
    rintro _ _ _ ⟨p, rfl, rfl, rfl⟩ _
    exact ⟨p.next.config true, allocation_step (target_edge p)⟩
  advance := by
    rintro _ _ _ ⟨out, state⟩ ⟨p, rfl, rfl, rfl⟩ real
    have same := Entry.Scheduled.primitive_unique (target_edge p) real
    have sameConfig : p.next.config true = (out, state) := same
    rw [← sameConfig]
    refine ⟨p.sourceCount, p.next.rank, p.next.config false, source_trace p, ?_,
      p.next, rfl, rfl, rfl⟩
    cases p <;> decide

private def phaseAt : Nat → Phase := Nat.rec .callG fun _ p => p.next

def targetStream : Stream (program true) initial :=
  ⟨fun n => (phaseAt n).config true, fun _ => 1, rfl,
    fun n => ⟨_, _, allocation_step (target_edge (phaseAt n)), rfl, rfl⟩, fun _ => by decide⟩

/-- This concrete zero-source step occurs between dispatching g and the
first write. It preserves the source config and consumes the rank. -/
theorem administrative_stutter :
    simulation.related 1 (targetStream.point 1) (targetStream.point 2) ∧
    Edge (program true) (targetStream.point 1) (targetStream.point 2) ∧
    Trace (program false) 0 (targetStream.point 2) (targetStream.point 2) ∧
    simulation.related 0 (targetStream.point 2) (targetStream.point 2) := by
  exact ⟨⟨.administrative, rfl, rfl, rfl⟩, allocation_step (target_edge .administrative), ⟨rfl, rfl⟩,
    .storeSix, rfl, rfl, rfl⟩

private theorem periodic (n : Nat) : phaseAt (7 + n) = phaseAt n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Phase.next ih

private theorem repeat_point (n step : Nat) : targetStream.point (7 * n + step) = targetStream.point step := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 7 * (n + 1) + step = 7 + (7 * n + step) by omega]
    exact (congrArg (Phase.config true) (periodic _)).trans ih

theorem recursive_stores_fair :
    ∃ matched : Match simulation targetStream initial 0,
      Nonempty (Reblocked matched) ∧
      Concurrent.FairDiverges (Entry.Scheduled.Step (program true)) initial.pool ∧
      ∀ round, (matched.sourceAt (7 * round + 3)).2.heap place.location = some (.integer 6) ∧
        (matched.sourceAt (7 * round + 7)).2.heap place.location = some (.integer 5) := by
  have seed : simulation.related 0 initial initial := ⟨.callG, rfl, rfl, rfl⟩
  obtain ⟨matched⟩ := match_stream targetStream seed
  obtain ⟨run, fair, _⟩ := stream_schedules targetStream
  have byte (i : Nat) :
      (matched.sourceAt i).2.heap place.location = (targetStream.point i).2.heap place.location :=
    congrArg (fun s : Sparse.State => s.heap place.location) (simulation.state (matched.related i)).symm
  refine ⟨matched, reblock matched, ⟨run, fair⟩, fun round => ⟨?_, ?_⟩⟩
  · rw [byte, repeat_point round 3]
    rfl
  · rw [byte, repeat_point round 7]
    rfl

theorem recursive_fair_divergence :
    Concurrent.FairDiverges (Entry.Scheduled.Step (program true)) initial.pool ∧
    Concurrent.FairDiverges (Entry.Scheduled.Step (program false)) initial.pool := by
  obtain ⟨_, _, actual, _⟩ := recursive_stores_fair
  have seed : simulation.related 0 initial initial := ⟨.callG, rfl, rfl, rfl⟩
  exact ⟨actual, fair_divergence seed actual⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Cycle
