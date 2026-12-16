module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Traces.Observations
import Silmaril.Proofs.Calculi.MLIRSSA.Ordered.Loops.Traces.Outcomes

public section

namespace Silmaril.MLIRSSA.Ordered.Loops.Traces.Proofs

open Silmaril.SSA.RVSDG (Dialect)
open _root_.SSA (Tree)
open Cslib (LTS)

variable {V : Type} {D : Dialect.{0,0} V PUnit} {M : Model D} {b : Row V}
  {t : Behavior M b} {u v : Ending M b}

private theorem end_terminal (h : treeEnd t u) : (treeLTS M (Result M b)).IsTerminal t := by
  intro e z tr
  cases u with
  | returned r =>
    obtain ⟨k, eq, _⟩ := tr
    exact Tree.ret_ne_node r _ k (h.symm.trans eq)
  | silent =>
    obtain ⟨k, eq, _⟩ := tr
    exact Tree.bot_ne_node _ k (h.symm.trans eq)
  | blocked a =>
    obtain ⟨⟨_, rfl⟩, off⟩ := h
    obtain ⟨_, ok, _⟩ := step_node M tr
    rw [off] at ok
    exact ok

private theorem end_unique (h : treeEnd t u) (k : treeEnd t v) : u = v := by
  cases u <;> cases v
  · exact congrArg _ (Tree.ret_inj (h.symm.trans k))
  · obtain ⟨⟨_, eq⟩, _⟩ := k
    exact (Tree.ret_ne_node _ _ _ (h.symm.trans eq)).elim
  · exact (Tree.bot_ne_ret _ (k.symm.trans h)).elim
  · obtain ⟨⟨_, eq⟩, _⟩ := h
    exact (Tree.ret_ne_node _ _ _ (k.symm.trans eq)).elim
  · obtain ⟨⟨_, e⟩, _⟩ := h
    obtain ⟨⟨_, f⟩, _⟩ := k
    exact congrArg _ (Tree.node_act_inj (e.symm.trans f))
  · obtain ⟨⟨_, eq⟩, _⟩ := h
    exact (Tree.bot_ne_node _ _ (k.symm.trans eq)).elim
  · exact (Tree.bot_ne_ret _ (h.symm.trans k)).elim
  · obtain ⟨⟨_, eq⟩, _⟩ := k
    exact (Tree.bot_ne_node _ _ (h.symm.trans eq)).elim
  · rfl

theorem terminal_iff (h : treeEnd t u) (o : Observation M b) :
    treeObserves t o ↔ o = .after [] u := by
  refine ⟨?_, fun eq => eq.symm ▸ ⟨t, .refl, h⟩⟩
  cases o with
  | forever es =>
    rintro ⟨xs, rfl, path⟩
    exact (end_terminal h _ _ (path 0)).elim
  | after es last =>
    rintro ⟨z, path, k⟩
    cases path with
    | refl => rw [end_unique k h]
    | stepL tr _ => exact (end_terminal h _ _ tr).elim

section Deterministic

variable (det : ∀ a, (allowed M a).Subsingleton)

include det

private theorem step_unique {e f : Event M} {x y : Behavior M b}
    (h : (treeLTS M (Result M b)).Tr t e x) (k : (treeLTS M (Result M b)).Tr t f y) :
    e = f ∧ x = y := by
  rcases e with ⟨a, r⟩
  obtain ⟨g, rfl, ok, rfl⟩ := h
  obtain ⟨s, live, rfl, rfl⟩ := step_node M k
  have eq : r = s := det a ok live
  cases eq
  exact ⟨rfl, rfl⟩

private theorem after_unique {es : Trace M} {o : Observation M b}
    (h : treeObserves t (.after es u)) (k : treeObserves t o) : .after es u = o := by
  obtain ⟨r, path, stop⟩ := h
  induction path generalizing o with
  | refl => exact ((terminal_iff stop _).1 k).symm
  | stepL step path ih =>
    cases o with
    | after fs v =>
      obtain ⟨_, path', stop'⟩ := k
      cases path' with
      | refl => exact (end_terminal stop' _ _ step).elim
      | stepL next rest =>
        obtain ⟨rfl, rfl⟩ := step_unique det step next
        cases ih (o := .after _ v) ⟨_, rest, stop'⟩ stop
        rfl
    | forever fs =>
      obtain ⟨xs, first, path'⟩ := k
      have next := path' 0
      change (treeLTS M _).Tr (xs 0) (fs 0) (xs 1) at next
      rw [first] at next
      have eq := (step_unique det step next).2
      cases ih (o := .forever (fun n => fs (n + 1)))
        ⟨fun n => xs (n + 1), eq.symm, fun n => path' (n + 1)⟩ stop

theorem observation_unique {o p : Observation M b}
    (h : treeObserves t o) (k : treeObserves t p) : o = p := by
  cases o with
  | after es u => exact after_unique det h k
  | forever es =>
    cases p with
    | after fs v => exact (after_unique det k h).symm
    | forever fs =>
      obtain ⟨xs, first, hx⟩ := h
      obtain ⟨ys, start, hy⟩ := k
      have step (n) (eq : xs n = ys n) : es n = fs n ∧ xs (n + 1) = ys (n + 1) := by
        have left : (treeLTS M _).Tr (xs n) (es n) (xs (n + 1)) := hx n
        rw [eq] at left
        exact step_unique det left (hy n)
      have same (n) : xs n = ys n := by
        induction n with
        | zero => exact first.trans start.symm
        | succ n ih => exact (step n ih).2
      exact congrArg _ (funext fun n => (step n (same n)).1)

end Deterministic
end Silmaril.MLIRSSA.Ordered.Loops.Traces.Proofs
