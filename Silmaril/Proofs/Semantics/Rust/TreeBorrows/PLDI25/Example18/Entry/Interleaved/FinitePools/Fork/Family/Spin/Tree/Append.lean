module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Frame
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.Plans

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.Entry.Interleaved.FinitePools.Fork
open Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin (Site park)
open Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree

theorem append_length (p : Pool) (i : Nat) (next : Thread) (child : Source.Expr) :
    (replaceAndAppend p i next p.state [child]).threads.length = p.threads.length + 1 := by
  simp [replaceAndAppend, Concurrent.Pool.replace]

theorem append_child (p : Pool) (i : Nat) (next : Thread) (child : Source.Expr) :
    (replaceAndAppend p i next p.state [child]).threads[p.threads.length]? = some (asThread child) := by
  rw [replaceAndAppend, Concurrent.Pool.replace, List.getElem?_append_right (by simp)]
  simp

theorem append_parent {p : Pool} {i : Nat} (next : Thread) (child : Source.Expr)
    (bound : i < p.threads.length) :
    (replaceAndAppend p i next p.state [child]).threads[i]? = some next := by
  rw [replaceAndAppend, Concurrent.Pool.replace, List.getElem?_append_left (by simpa using bound),
    List.getElem?_set_self bound]

theorem parkFor_length (site : Option Site) (p : Pool) :
    (parkFor site p).threads.length = p.threads.length := by
  cases site with
  | none => rfl
  | some loop => exact park_length loop p

theorem parkFor_state (site : Option Site) (p : Pool) : (parkFor site p).state = p.state := by
  cases site <;> rfl

theorem viewFor_length (site : Option Site) (plans : Plans) (p : Pool) :
    (viewFor site plans p).threads.length = p.threads.length :=
  (Family.mask_length ..).trans (parkFor_length site p)

theorem viewFor_state (site : Option Site) (plans : Plans) (p : Pool) :
    (viewFor site plans p).state = p.state :=
  parkFor_state site p

theorem not_loop {site : Option Site} {plans : Plans} {j : Nat} {plan : Plan}
    (ordinary : LoopOrdinary site plans) (found : plans[j]? = some (some plan)) :
    ∀ loop, site = some loop → j ≠ loop.peer := by
  intro loop marked eq
  subst site
  rw [eq, ordinary] at found
  cases found

/-- The finite view keeps masked code and reflects the actual new state. -/
theorem view_replace_pending (site : Option Site) (plans : Plans) (p : Pool) {j : Nat} {plan : Plan}
    (found : plans[j]? = some (some plan)) (ordinary : LoopOrdinary site plans)
    (bound : j + 1 < p.threads.length) (next : Thread) (state : Sparse.State) :
    viewFor site plans (p.replace (j + 1) next state) =
      (viewFor site plans p).replace (j + 1) (.inr (.val [])) state := by
  have commute : parkFor site (p.replace (j + 1) next state) =
      (parkFor site p).replace (j + 1) next state := by
    cases site with
    | none => rfl
    | some loop =>
      change park loop (p.replace (j + 1) next state) = (park loop p).replace (j + 1) next state
      rw [park_replace, ite_eq_right (fun eq => not_loop ordinary found loop rfl (Nat.succ.inj eq))]
  rw [viewFor, commute]
  let q := parkFor site p
  have qBound : j + 1 < q.threads.length := parkFor_length site p ▸ bound
  have maskedBound : j + 1 < (Family.mask (maskPlans plans) q).threads.length := by
    rwa [Family.mask_length]
  suffices same : (Family.mask (maskPlans plans) (q.replace (j + 1) next state)).threads =
      ((Family.mask (maskPlans plans) q).replace (j + 1) (.inr (.val [])) state).threads by
    exact congrArg (fun ts => (⟨ts, state⟩ : Pool)) same
  apply List.ext_getElem?
  intro k
  rw [Family.mask_lookup]
  change Option.map _ (q.threads.set (j + 1) next)[k]? =
    ((Family.mask (maskPlans plans) q).threads.set (j + 1) (.inr (.val [])))[k]?
  by_cases same : k = j + 1
  · subst k
    rw [List.getElem?_set_self qBound, List.getElem?_set_self maskedBound, pending_view, found]
    rfl
  · rw [List.getElem?_set_ne (Ne.symm same), List.getElem?_set_ne (Ne.symm same), Family.mask_lookup]

/-- Appending a pending child uses its physical expression and hides it only
in the finite matching view. The old positions and shared state coincide. -/
theorem view_append (site : Option Site) (plans : Plans) (plan : Plan) (p : Pool) (j : Nat) (next : Thread)
    (child : Source.Expr) (length : p.threads.length = plans.length + 1)
    (loopBound : ∀ loop, site = some loop → loop.peer + 1 < p.threads.length)
    (apart : ∀ loop, site = some loop → j ≠ loop.peer) :
    viewFor site (consume plans j plan) (replaceAndAppend p (j + 1) next p.state [child]) =
      replaceAndAppend (viewFor site plans p) (j + 1)
        (if plan.parentNext.isSome then .inr (.val []) else next) p.state
        [if plan.next.isSome then .val [] else child] := by
  have commute : parkFor site (replaceAndAppend p (j + 1) next p.state [child]) =
      replaceAndAppend (parkFor site p) (j + 1) next (parkFor site p).state [child] := by
    cases site with
    | none => rfl
    | some loop =>
      exact park_append loop p (fun eq => apart loop rfl (Nat.succ.inj eq)) (loopBound loop rfl) next child
  rw [viewFor, commute, viewFor, parkFor_state]
  let q := parkFor site p
  let parentView : Thread := if plan.parentNext.isSome then .inr (.val []) else next
  let childView : Source.Expr := if plan.next.isSome then .val [] else child
  have len : q.threads.length = plans.length + 1 := (parkFor_length ..).trans length
  have oldLen : (Family.mask (maskPlans plans) q).threads.length = q.threads.length := Family.mask_length ..
  suffices same :
      (Family.mask (maskPlans (consume plans j plan))
        (replaceAndAppend q (j + 1) next q.state [child])).threads =
      (replaceAndAppend (Family.mask (maskPlans plans) q) (j + 1) parentView q.state [childView]).threads by
    rw [show q.state = p.state from parkFor_state site p] at same
    exact congrArg (fun ts => (⟨ts, p.state⟩ : Pool)) same
  apply List.ext_getElem?
  intro i
  by_cases old : i < q.threads.length
  · have old' : i < (Family.mask (maskPlans plans) q).threads.length := oldLen.symm ▸ old
    rw [Family.mask_lookup]
    simp only [replaceAndAppend, Concurrent.Pool.replace, List.map_singleton]
    rw [List.getElem?_append_left (by simpa using old), List.getElem?_append_left (by simpa using old')]
    by_cases selected : i = j + 1
    · subst i
      have jBound : j < plans.length := by omega
      rw [List.getElem?_set_self old, List.getElem?_set_self old', pending_view, consume_parent _ jBound]
      cases h : plan.parentNext <;> simp [parentView, h]
    · rw [List.getElem?_set_ne (Ne.symm selected), List.getElem?_set_ne (Ne.symm selected), Family.mask_lookup]
      have same : Family.pendingAt (maskPlans (consume plans j plan)) i =
          Family.pendingAt (maskPlans plans) i := by
        cases i with
        | zero => rfl
        | succ k =>
          rw [pending_view, pending_view, consume_other _ (by omega) (by omega)]
      rw [same]
  · by_cases born : i = q.threads.length
    · subst i
      rw [Family.mask_lookup, append_child]
      have found := append_child (Family.mask (maskPlans plans) q) (j + 1) parentView childView
      rw [oldLen] at found
      have found' : (replaceAndAppend (Family.mask (maskPlans plans) q) (j + 1) parentView q.state
          [childView]).threads[q.threads.length]? = some (asThread childView) := found
      rw [found', len, pending_view, consume_child]
      cases h : plan.next <;> simp [childView, h, asThread] <;> rfl
    · have past : q.threads.length + 1 ≤ i := by omega
      rw [List.getElem?_eq_none (by rw [Family.mask_length, append_length]; exact past),
        List.getElem?_eq_none (by simpa [replaceAndAppend, Concurrent.Pool.replace, Family.mask_length] using past)]

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree
