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

end Silmaril.MLIRSSA.Ordered.Loops.Traces.Proofs
