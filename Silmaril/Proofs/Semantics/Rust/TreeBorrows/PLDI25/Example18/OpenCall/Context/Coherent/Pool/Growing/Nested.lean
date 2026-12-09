module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Thms
public import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Client
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Administrative
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.EmptyMain.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Fair.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Concurrent.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Nested

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.OpenCall (seq)
open Example18.OpenCall.Context.Whole.EmptyMain (local_replay)
open Example18.OpenCall.Context.Coherent.Pool (Compatible)
open Example18.OpenCall.Context.Coherent.Pool.Growing
open Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Client
  (program call peer peer_seed loop_compatible target_cycle)
open Example18.Entry.Interleaved.FinitePools
open Example18.Entry.Interleaved.FinitePools.Fork

private def poison : Source.Result := .val [.poison]
private def discard (e : Source.Expr) : Source.Expr := seq poison.toExpr e
private def returned (value : Int) : Source.Result := .val [.integer value]

def grandchild (target : Bool) : Source.Expr :=
  if target then (returned 53).toExpr else discard (returned 53).toExpr

def child (target : Bool) : Source.Expr := seq (.fork (grandchild target)) (returned 47).toExpr

private def parentAgain : Source.Expr := seq (.fork (returned 59).toExpr) (returned 31).toExpr

private def physical (peers : List Thread) : Example18.Pool := ⟨.inl call :: peers, Sparse.empty⟩

def initial (target : Bool) : Example18.Pool :=
  physical [.inl (seq (.fork (child target)) parentAgain)]

def born (target : Bool) : Example18.Pool :=
  physical [.inl (discard parentAgain), .inl (child target)]

def nested (target : Bool) : Example18.Pool :=
  physical [.inl (discard parentAgain), .inl (discard (returned 47).toExpr), asThread (grandchild target)]

private def readyAgain : Example18.Pool :=
  physical [.inl parentAgain, .inl (discard (returned 47).toExpr), .inr (returned 53)]

def parked : Example18.Pool :=
  physical [.inr (returned 31), .inr (returned 47), .inr (returned 53), .inr (returned 59)]

private def slots := Administrative.extend (fun _ => peer) 1

private theorem compatible : Compatible slots := Administrative.compatible loop_compatible 1

private theorem result_at {i rank : Nat} (bound : 1 ≤ i) (v : Source.Result) :
    At slots 2 i rank Sparse.empty Sparse.empty (.inr v) (.inr v) := by
  have norm : asThread v.toExpr = .inr v := by cases v <;> rfl
  rw [← norm]
  exact .ordinary (Administrative.new_slot _ bound (.result v))

private theorem repeat_at :
    At slots 2 1 5 Sparse.empty Sparse.empty (.inl parentAgain) (.inl parentAgain) := by
  apply At.fork (pt := (returned 31).toExpr) (ps := (returned 31).toExpr)
    (ct := (returned 59).toExpr) (cs := (returned 59).toExpr)
    (childRank := fun _ => 7)
  · exact result_at (by decide) (returned 31)
  · intro i available
    exact result_at (by omega) (returned 59)

private theorem child_at {i : Nat} (available : 2 ≤ i) :
    At slots 2 i 9 Sparse.empty Sparse.empty (.inl (child true)) (.inl (child false)) := by
  apply At.fork (pt := (returned 47).toExpr) (ps := (returned 47).toExpr)
    (ct := grandchild true) (cs := grandchild false) (childRank := fun _ => 11)
  · exact result_at (by omega) (returned 47)
  · intro j fresh
    exact .ordinary (Administrative.delayed_slot (fun _ => peer) (v := returned 53)
      (by omega : 1 ≤ j) (.discard poison .result))

private def seedRank (i : Nat) := if i = 1 then 5 else 0

private theorem initial_related : Related slots seedRank (initial true) (initial false) := by
  refine ⟨rfl, ?_⟩
  intro i a b atT atS
  match i with
  | 0 =>
    cases Option.some.inj atT
    cases Option.some.inj atS
    apply At.ordinary
    rw [show slots 0 = peer from Administrative.extend_old (fun _ => peer) (by decide : 0 < 1)]
    exact peer_seed _ _
  | 1 =>
    cases Option.some.inj atT
    cases Option.some.inj atS
    exact At.fork repeat_at (fun _ => 9) fun i available => child_at available
  | _ + 2 => simp [initial, physical] at atT

theorem first_birth (side : Bool) :
    Fork.Step (program side) (initial side) 1 [child side] (born side) :=
  fork_selected rfl

theorem child_birth (side : Bool) :
    Fork.Step (program side) (born side) 2 [grandchild side] (nested side) :=
  fork_selected rfl

private theorem cycle_at (tail : List Thread) :
    Finite.Steps (program true) (physical tail) [0, 0] (physical tail) :=
  Finite.of_scheduled ((local_replay (target_cycle Sparse.empty)).toPool
    (pool := physical tail) (i := 0) rfl)

private theorem first_round :
    Finite.Steps (program true) (initial true) [0, 0, 1] (born true) :=
  Finite.append (cycle_at _) (.cons (first_birth true) .refl)

private theorem nested_round :
    Finite.Steps (program true) (born true) [2, 0, 0, 1] readyAgain :=
  .cons (child_birth true) (Finite.append (cycle_at _) (.cons (discard_selected rfl) .refl))

private theorem repeated_round :
    Finite.Steps (program true) readyAgain [1, 2, 1, 0, 0] parked := by
  let second := replaceAndAppend readyAgain 1 (.inl (discard (returned 31).toExpr))
    readyAgain.state [(returned 59).toExpr]
  have fork : Fork.Step (program true) readyAgain 1 [(returned 59).toExpr] second :=
    fork_selected rfl
  have childDone := discard_selected (program := program true) (i := 2) (result := poison)
    (tail := (returned 47).toExpr) (pool := second) rfl
  exact .cons fork (.cons childDone (.cons (discard_selected (result := poison) rfl) (cycle_at _)))

private def run : Fair.Run (program true) (initial true) where
  pool
    | 0 => initial true
    | 1 => born true
    | 2 => readyAgain
    | _ + 3 => parked
  schedule
    | 0 => [0, 0, 1]
    | 1 => [2, 0, 0, 1]
    | 2 => [1, 2, 1, 0, 0]
    | _ + 3 => [0, 0]
  start := rfl
  steps := by
    intro n
    match n with
    | 0 => exact first_round
    | 1 => exact nested_round
    | 2 => exact repeated_round
    | _ + 3 => exact cycle_at _
  nonempty := by
    intro n
    match n with
    | 0 | 1 | 2 | _ + 3 => nofun

private theorem fair : run.Fair := by
  intro n i ⟨e, found⟩
  match n with
  | 0 =>
    match i with
    | 0 | 1 => simp [run]
    | _ + 2 => simp [run, initial, physical] at found
  | 1 =>
    match i with
    | 0 | 1 | 2 => simp [run]
    | _ + 3 => simp [run, born, physical] at found
  | 2 =>
    match i with
    | 0 | 1 | 2 => simp [run]
    | 3 => cases found
    | _ + 4 => simp [run, readyAgain, physical] at found
  | _ + 3 =>
    match i with
    | 0 => simp [run]
    | 1 | 2 | 3 | 4 => cases found
    | _ + 5 => simp [run, parked, physical] at found

/-- The original slot is selected after the child's fork, and the parent
then forks again. The resulting physical fair run transfers to the source
table with the delayed grandchild return. -/
theorem checked_execution :
    Fork.Step (program true) (initial true) 1 [child true] (born true) ∧
    Fork.Step (program false) (initial false) 1 [child false] (born false) ∧
    Fork.Step (program true) (born true) 2 [grandchild true] (nested true) ∧
    Fork.Step (program false) (born false) 2 [grandchild false] (nested false) ∧
    Finite.Steps (program true) (nested true) [0, 0, 1, 1, 2, 1, 0, 0] parked ∧
    (parked.threads[4]? = some (.inr (.val [.integer 59]))) ∧
    (∃ matched : Fair.Run (program false) (initial false), matched.Fair) := by
  have after : Finite.Steps (program true) (nested true) [0, 0, 1] readyAgain :=
    Finite.append (cycle_at _) (.cons (discard_selected rfl) .refl)
  obtain ⟨matched, fairSource, _⟩ := match_rounds compatible initial_related run fair
  exact ⟨first_birth true, first_birth false, child_birth true, child_birth false,
    Finite.append after repeated_round, rfl, matched, fairSource⟩

theorem adequate : Adequacy (program true) (program false) Eq (initial true) (initial false) :=
  Example18.OpenCall.Context.Coherent.Pool.Growing.adequacy compatible initial_related

theorem observes_grandchild :
    ∃ js last, Finite.Steps (program false) (initial false) js last ∧
      last.threads[3]? = some (.inr (.val [.integer 53])) := by
  have reached := Finite.append first_round (Finite.append nested_round repeated_round)
  obtain ⟨js, last, _, steps, seen, rfl⟩ := adequate.2.1 (i := 3) reached
    (value := returned 53) rfl
  exact ⟨js, last, steps, seen⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Nested
