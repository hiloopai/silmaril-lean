module

public import Silmaril.SSA.Isotope.Institution.UndefinedBehaviour.LambdaSSA.Overlay.Feedback.Elimination.Transport.Defs
public import Silmaril.Semantics.Elgot.Thms

public section

namespace Silmaril.Proofs.Isotope.LambdaSSA.UB.Overlay.Feedback.Graph

open Silmaril.Isotope.LambdaSSA.UB.Overlay.Feedback (Graph)
open Silmaril.Elgot (iter)
open Silmaril.Elgot.Part (Runs mem_iter_iff)
open Relation (ReflTransGen)

universe u

variable {P O : Type u} (next : P → P ⊕ O) (diverge : O)

local notation "runBody" => fun p => (Part.some (Sum.swap (next p)) : Part (O ⊕ P))
local notation "graph" => Graph.transitions next diverge

private theorem finite_iff (p : P) (o : O) :
    (graph).Finite p o ↔ Runs (runBody) p o := by
  constructor
  · rintro ⟨q, path, terminal⟩
    induction path using ReflTransGen.head_induction_on with
    | refl =>
      exact .done (Part.mem_some_iff.mpr (congrArg Sum.swap terminal).symm)
    | @head a b edge path ih =>
      exact .more (Part.mem_some_iff.mpr (congrArg Sum.swap edge).symm) ih
  · intro execution
    induction execution with
    | @done a b stop =>
      exact ⟨a, .refl, by simpa [Graph.transitions] using (congrArg Sum.swap (Part.mem_some_iff.mp stop)).symm⟩
    | @more a b o step _ ih =>
      obtain ⟨q, path, stop⟩ := ih
      exact ⟨q, .head (by simpa [Graph.transitions] using (congrArg Sum.swap (Part.mem_some_iff.mp step)).symm) path, stop⟩

private theorem no_stop_of_infinite {p : P} {o : O}
    (finite : Runs (runBody) p o) : ¬ (graph).Infinite p := by
  induction finite with
  | @done p o done =>
    rintro ⟨path, first, edges⟩
    have edge := edges 0
    change next (path 0) = .inl (path 1) at edge
    rw [first] at edge
    have endEq : next p = .inr o := by
      simpa using (congrArg Sum.swap (Part.mem_some_iff.mp done)).symm
    rw [endEq] at edge
    cases edge
  | @more p q o step _ ih =>
    rintro ⟨path, first, edges⟩
    have edge := edges 0
    change next (path 0) = .inl (path 1) at edge
    rw [first] at edge
    have nextEq : next p = .inl q := by
      simpa [Graph.transitions] using (congrArg Sum.swap (Part.mem_some_iff.mp step)).symm
    exact ih ⟨fun n => path (n + 1), Sum.inl.inj (edge.symm.trans nextEq), fun n => edges (n + 1)⟩

private theorem infinite_of_no_stop (p : P) (noStop : ¬ ∃ o, Runs (runBody) p o) :
    (graph).Infinite p := by
  let advance (q : P) := (next q).elim id (fun _ => q)
  let path n := (advance^[n]) p
  have advance_path (n : Nat) : path (n + 1) = advance (path n) := Function.iterate_succ_apply' _ _ _
  have noRun (n : Nat) : ¬ ∃ o, Runs (runBody) (path n) o := by
    induction n with
    | zero => exact noStop
    | succ n ih =>
      intro ⟨o, finite⟩
      rw [advance_path] at finite
      cases h : next (path n) with
      | inl q =>
        have edge : Sum.inr q ∈ runBody (path n) := Part.mem_some_iff.mpr (congrArg Sum.swap h).symm
        exact ih ⟨o, .more edge (by simpa only [advance, h, Sum.elim_inl, id_eq] using finite)⟩
      | inr o' =>
        exact ih ⟨o', .done (Part.mem_some_iff.mpr (congrArg Sum.swap h).symm)⟩
  refine ⟨path, rfl, fun n => ?_⟩
  change next (path n) = .inl (path (n + 1))
  rw [advance_path]
  cases h : next (path n) with
  | inl q => simp only [advance, h, Sum.elim_inl, id_eq]
  | inr o => exact (noRun n ⟨o, .done (Part.mem_some_iff.mpr (congrArg Sum.swap h).symm)⟩).elim

theorem close_iter (p : P) :
    (graph).close p =
      WithTop.some {o | o ∈ iter (m := Part) (runBody) p ∨
        o = diverge ∧ ¬ (iter (m := Part) (runBody) p).Dom} := by
  have safe : ¬ (graph).ReachesUB p := by
    intro h
    obtain ⟨_, _, impossible⟩ := h
    exact impossible
  simp [Graph.close, safe]
  ext o
  change (graph).Finite p o ∨ o = diverge ∧ (graph).Infinite p ↔ _
  simp only [Set.mem_ofPred_eq, finite_iff next diverge p o, mem_iter_iff]
  have infinite : (graph).Infinite p ↔ ¬ (iter (m := Part) (runBody) p).Dom := by
    change (graph).Infinite p ↔ ¬ ∃ o, Runs (runBody) p o
    exact ⟨fun path ⟨_, finite⟩ => no_stop_of_infinite next diverge finite path,
      infinite_of_no_stop next diverge p⟩
  rw [infinite]

end Silmaril.Proofs.Isotope.LambdaSSA.UB.Overlay.Feedback.Graph
