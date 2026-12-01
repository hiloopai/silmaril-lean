module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.Entry.Interleaved.FinitePools
open Example18.Entry.Interleaved.FinitePools.Fork
open Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop
open OpenCall (Program)

theorem park_lookup (loops : Layout) (p : Pool) (i : Nat) :
    (park loops p).threads[i]? = p.threads[i]?.map (hide loops i) :=
  List.getElem?_mapIdx

theorem park_length (loops : Layout) (p : Pool) :
    (park loops p).threads.length = p.threads.length :=
  List.length_mapIdx

/-- A selection remains visible when its index is slot zero or has no
additional loop certificate. -/
@[expose] def Visible (loops : Layout) : Nat → Prop
  | 0 => True
  | j + 1 => loops.at j = none

theorem visible_at {loops : Layout} {p : Pool} {i : Nat} (atIndex : Visible loops i) :
    (park loops p).threads[i]? = p.threads[i]? := by
  rw [park_lookup]
  cases i with
  | zero => cases p.threads[0]? <;> rfl
  | succ j =>
    change loops.at j = none at atIndex
    change p.threads[j + 1]?.map (fun thread => if (loops.at j).isSome then .inr (.val []) else thread) = _
    simp [atIndex]

theorem visible_of_live {loops : Layout} {p : Pool} {i : Nat} {e : Source.Expr}
    (found : (park loops p).threads[i]? = some (.inl e)) : Visible loops i := by
  cases i with
  | zero => trivial
  | succ j =>
    change loops.at j = none
    cases atLoop : loops.at j with
    | none => rfl
    | some loop =>
      rw [park_lookup] at found
      change p.threads[j + 1]?.map (fun thread => if (loops.at j).isSome then .inr (.val []) else thread) = _ at found
      simp only [atLoop, Option.isSome_some, ite_true] at found
      cases p.threads[j + 1]? <;> simp_all

private theorem park_append {loops : Layout} {p : Pool} {i : Nat} {next : Thread}
    {state : Sparse.State} {spawned : List Source.Expr}
    (atIndex : Visible loops i) (bound : loops.length + 1 ≤ p.threads.length) :
    park loops (replaceAndAppend p i next state spawned) =
      replaceAndAppend (park loops p) i next state spawned := by
  suffices same : (park loops (replaceAndAppend p i next state spawned)).threads =
      (replaceAndAppend (park loops p) i next state spawned).threads by
    exact congrArg (fun ts => (⟨ts, state⟩ : Pool)) same
  apply List.ext_getElem?
  intro k
  rw [park_lookup]
  by_cases old : k < p.threads.length
  · have oldParked : k < (park loops p).threads.length := park_length loops p ▸ old
    simp only [replaceAndAppend, Concurrent.Pool.replace]
    rw [List.getElem?_append_left (by simpa using old), List.getElem?_append_left (by simpa using oldParked)]
    by_cases selected : k = i
    · subst k
      rw [List.getElem?_set_self old, List.getElem?_set_self oldParked]
      cases i with
      | zero => rfl
      | succ j =>
        change loops.at j = none at atIndex
        simp [hide, atIndex]
    · rw [List.getElem?_set_ne (Ne.symm selected), List.getElem?_set_ne (Ne.symm selected), park_lookup]
  · have past := Nat.le_of_not_gt old
    have newborn : Visible loops k := by
      cases k with
      | zero => omega
      | succ j =>
        change loops.at j = none
        simp [Layout.at, List.getElem?_eq_none (by omega : loops.length ≤ j)]
    have applied : hide loops k = id := by
      funext thread
      cases k with
      | zero => rfl
      | succ j =>
        change loops.at j = none at newborn
        simp [hide, newborn]
    simp only [applied, Option.map_id_fun, replaceAndAppend, Concurrent.Pool.replace,
      List.length_set, park_length,
      List.getElem?_append_right (by simpa using past : (p.threads.set i next).length ≤ k),
      List.getElem?_append_right (by simpa [park_length] using past : ((park loops p).threads.set i next).length ≤ k)]
    rfl

theorem step_project {loops : Layout} {program : Program} {p q : Pool} {i : Nat} {spawned : List Source.Expr}
    (bound : loops.length + 1 ≤ p.threads.length) (atIndex : Visible loops i)
    (edge : Step program p i spawned q) : Step program (park loops p) i spawned (park loops q) := by
  cases edge with
  | run found primitive =>
    rw [park_append atIndex bound]
    exact .run ((visible_at atIndex).trans found) primitive

theorem step_lift {loops : Layout} {program : Program} {p q : Pool} {i : Nat} {spawned : List Source.Expr}
    (bound : loops.length + 1 ≤ p.threads.length) (edge : Step program (park loops p) i spawned q) :
    ∃ actual, Step program p i spawned actual ∧ park loops actual = q := by
  cases edge with
  | run found primitive =>
    have atIndex := visible_of_live found
    exact ⟨_, .run ((visible_at atIndex).symm.trans found) primitive, park_append atIndex bound⟩

theorem bound_step {loops : Layout} {program : Program} {p q : Pool} {i : Nat} {spawned : List Source.Expr}
    (bound : loops.length + 1 ≤ p.threads.length) (edge : Step program p i spawned q) :
    loops.length + 1 ≤ q.threads.length := by
  cases edge
  simp [replaceAndAppend, Concurrent.Pool.replace]
  omega

theorem steps_lift {loops : Layout} {program : Program} {p q : Pool} {schedule : List Nat}
    (bound : loops.length + 1 ≤ p.threads.length) (trace : Finite.Steps program (park loops p) schedule q) :
    ∃ actual, Finite.Steps program p schedule actual ∧ park loops actual = q := by
  generalize proj : park loops p = start at trace
  induction trace generalizing p with
  | refl => exact ⟨_, .refl, proj⟩
  | cons edge _ ih =>
    obtain ⟨next, actual, rfl⟩ := step_lift bound (proj.symm ▸ edge)
    obtain ⟨last, tail, rfl⟩ := ih (bound_step bound actual) rfl
    exact ⟨_, .cons actual tail, rfl⟩

theorem steps_bound {loops : Layout} {program : Program} {p q : Pool} {schedule : List Nat}
    (bound : loops.length + 1 ≤ p.threads.length) (trace : Finite.Steps program p schedule q) :
    loops.length + 1 ≤ q.threads.length := by
  induction trace with
  | refl => exact bound
  | cons edge _ ih => exact ih (bound_step bound edge)

theorem safe_project {loops : Layout} {program : Program} {p : Pool}
    (bound : loops.length + 1 ≤ p.threads.length) (safe : Finite.Safe program p) :
    Finite.Safe program (park loops p) := by
  intro _ _ trace i e live
  obtain ⟨q, trace', rfl⟩ := steps_lift bound trace
  have atIndex := visible_of_live live
  obtain ⟨spawned, next, edge⟩ := safe trace' ((visible_at atIndex).symm.trans live)
  exact ⟨spawned, _, step_project (steps_bound bound trace') atIndex edge⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop
