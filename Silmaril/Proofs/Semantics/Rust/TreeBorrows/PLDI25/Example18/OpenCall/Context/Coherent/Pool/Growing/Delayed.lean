module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Thms
public import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Client
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Administrative
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.EmptyMain.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Fair.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Concurrent.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Delayed

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.OpenCall (seq)
open Example18.OpenCall.Context (allocation_step)
open Example18.OpenCall.Context.Coherent (bind_edge)
open Example18.OpenCall.Context.Whole.EmptyMain (local_replay)
open Example18.OpenCall.Context.Coherent.Pool (Compatible)
open Example18.OpenCall.Context.Coherent.Pool.Growing
open Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Client
  (program call peer peer_seed loop_compatible target_cycle)
open Example18.Entry.Interleaved.FinitePools
open Example18.Entry.Interleaved.FinitePools.Fork

def childResult : Source.Result := .val [.integer 47]
private def parentResult : Source.Result := .val [.integer 31]
private def discard (r : Source.Result) : Source.Expr := seq (.val [.poison]) r.toExpr

def childCode (side : Bool) : Source.Expr :=
  if side then childResult.toExpr else discard childResult

private def physical (tail : List Thread) : Example18.Pool := ⟨.inl call :: tail, Sparse.empty⟩

def initial (side : Bool) : Example18.Pool :=
  physical [.inl (seq (.fork (childCode side)) parentResult.toExpr)]

def born (side : Bool) : Example18.Pool :=
  physical [.inl (discard parentResult), asThread (childCode side)]

private def parked : Example18.Pool := physical [.inr parentResult, .inr childResult]

private def slots := Administrative.extend (fun _ => peer) 1

private theorem compatible : Compatible slots := Administrative.compatible loop_compatible 1

private theorem initial_related : Related slots (fun _ => 0) (initial true) (initial false) := by
  refine ⟨rfl, ?_⟩
  intro i a b atT atS
  match i with
  | 0 =>
    cases Option.some.inj atT
    cases Option.some.inj atS
    apply At.ordinary
    rw [show slots 0 = peer from Administrative.extend_old (fun _ => peer) (show 0 < 1 by decide)]
    exact peer_seed _ _
  | 1 =>
    cases Option.some.inj atT
    cases Option.some.inj atS
    refine .fork (.ordinary (Administrative.new_slot _ (by decide : 1 ≤ 1) (.result parentResult))) (fun _ => 1) ?_
    intro j fresh
    exact .ordinary (Administrative.delayed_slot (fun _ => peer) (v := childResult)
      (show 1 ≤ j from Nat.le_trans (by decide : 1 ≤ 2) fresh) (.discard (.val [.poison]) .result))
  | i + 2 => simp [initial, physical] at atT

theorem birth (side : Bool) : Fork.Step (program side) (initial side) 1 [childCode side] (born side) :=
  fork_selected rfl

private theorem registered : Related slots (register (fun _ => 0) 2 1) (born true) (born false) :=
  register_child (i := 1) (t := initial true) (s := initial false) initial_related rfl rfl
    (.discard (.val [.poison]) (.val [.poison])
      (.ordinary (Administrative.new_slot _ (by decide : 1 ≤ 1) (.result parentResult))))
    (.ordinary (Administrative.delayed_slot (fun _ => peer) (v := childResult) (by decide : 1 ≤ 2)
      (.discard (.val [.poison]) .result)))

private theorem cycle_at (tail : List Thread) :
    Finite.Steps (program true) (physical tail) [0, 0] (physical tail) :=
  Finite.of_scheduled ((local_replay (target_cycle Sparse.empty)).toPool
    (pool := physical tail) (i := 0) rfl)

private theorem parent_discard : Fork.Step (program true) (born true) 1 [] parked := by
  have step := allocation_step (bind_edge (program := program true) none (.val [.poison]) parentResult.toExpr Sparse.empty)
  exact empty_step_iff.mpr (.run rfl ⟨_, step, rfl⟩)

private theorem born_round : Finite.Steps (program true) (born true) [0, 0, 1] parked :=
  Finite.append (cycle_at _) (.cons parent_discard .refl)

private theorem born_coverage : Fair.Covers (born true) [0, 0, 1] := by
  intro i ⟨e, found⟩
  match i with
  | 0 | 1 => simp
  | 2 => cases found
  | _ + 3 => simp [born, physical] at found

private theorem parked_coverage : Fair.Covers parked [0, 0] := by
  intro i ⟨e, found⟩
  match i with
  | 0 => simp
  | 1 | 2 => cases found
  | _ + 3 => simp [parked, physical] at found

private def after_birth_run : Fair.Run (program true) (born true) where
  pool
    | 0 => born true
    | _ + 1 => parked
  schedule
    | 0 => [0, 0, 1]
    | _ + 1 => [0, 0]
  start := rfl
  steps := by
    intro n
    cases n
    · exact born_round
    · exact cycle_at _
  nonempty := by intro n; cases n <;> nofun

private theorem after_birth_fair : after_birth_run.Fair := by
  intro n
  cases n
  · exact born_coverage
  · exact parked_coverage

private def full_run : Fair.Run (program true) (initial true) where
  pool
    | 0 => initial true
    | n + 1 => after_birth_run.pool n
  schedule
    | 0 => [0, 0, 1]
    | n + 1 => after_birth_run.schedule n
  start := rfl
  steps := by
    intro n
    cases n
    · exact Finite.append (cycle_at _) (.cons (birth true) .refl)
    · exact after_birth_run.steps _
  nonempty := by
    intro n
    cases n
    · nofun
    · exact after_birth_run.nonempty _

private theorem full_fair : full_run.Fair := by
  intro n
  cases n with
  | zero =>
    intro i ⟨e, found⟩
    match i with
    | 0 | 1 => simp [full_run]
    | _ + 2 => simp [full_run, initial, physical] at found
  | succ n => exact after_birth_fair n

/-- The physical birth creates a target result and a live source child.
The fair lift services that child at the first source round from the
birth boundary. The full run also transfers from before the fork. -/
theorem asynchronous_birth :
    Fork.Step (program true) (initial true) 1 [childCode true] (born true) ∧
    Fork.Step (program false) (initial false) 1 [childCode false] (born false) ∧
    (born true).threads[2]? = some (.inr childResult) ∧ activeAt (born false) 2 ∧
    (∃ matched : Fair.Run (program false) (born false), matched.Fair ∧
      2 ∈ matched.schedule 0 ∧ (matched.pool 1).threads[2]? = some (.inr childResult)) ∧
    (∃ matched : Fair.Run (program false) (initial false), matched.Fair) := by
  have live : activeAt (born false) 2 := ⟨childCode false, rfl⟩
  obtain ⟨matched, fair, index, _, _, _, paired, parts⟩ :=
    match_rounds compatible registered after_birth_run after_birth_fair
  have chosen := fair 0 2 (matched.start.symm ▸ live)
  have omitted (j : Nat) : 2 ∉ after_birth_run.schedule j := by cases j <;> simp [after_birth_run]
  have seen (j : Nat) : (after_birth_run.pool j).threads[2]? = some (.inr childResult) := by
    cases j <;> rfl
  obtain ⟨w, done⟩ :=
    Fair.Segment.finish_of_omission (parts 0).2 chosen (fun j _ _ => omitted j)
  have equal : childResult = w := observe_returned compatible (paired 1) (seen (index 1)) done
  subst w
  obtain ⟨full, fairFull, _⟩ := match_rounds compatible initial_related full_run full_fair
  exact ⟨birth true, birth false, rfl, live,
    ⟨matched, fair, chosen, done⟩, ⟨full, fairFull⟩⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Delayed
