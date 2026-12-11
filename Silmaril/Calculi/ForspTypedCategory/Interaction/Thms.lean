module

public import Silmaril.Calculi.ForspTypedCategory.Erasure.Thms
public import Silmaril.Calculi.ForspITree.Thms

/-! # Exact observations of interaction trees of typed Forsp programs -/

public section
namespace Silmaril.Calculi.ForspTypedCategory

open CategoryTheory ForspTyped Forsp.Reference

variable {A B : Interface} {body : Value}

/-- Finite observations of the erased arrow, with arbitrary primitive replies. -/
theorem tree_relation_iff (spec : Forsp.PrimSpec String Int64 Prim World) (f : A ⟶ B)
    (st : State) (r : Partial.Outcome String Int64 Prim World) :
    ForspITree.Returns spec (ForspITree.code rules f.erase st) r ↔
      (Except.ok st, r) ∈ ((erasure ⋙ ForspCategory.semantics rules spec).map f).rel := by
  change _ ↔ Partial.denote rules spec (eraseProgram f).body st r
  rw [eraseProgram_body, ForspITree.code_iff]

/-- With reference replies a related input gives exactly the store
specified by the joint semantics, even after relabelling. -/
theorem tree_returns_iff (f : A ⟶ B) (hb : Relabel f.erase body) (z : Realization A)
    (r : Partial.Outcome String Int64 Prim World) :
    ForspITree.Returns (Forsp.graph handler) (ForspITree.code rules body z.store) r ↔
      r = .ok (transport f hb z).store :=
  ForspITree.code_iff.trans (transport_iff f hb z r)

/-- Reference replies cannot get stuck, independently of typing. -/
theorem tree_not_blocked (body : Value) (st : State) :
    ¬ ForspITree.MayBlock (Forsp.graph handler) (ForspITree.code rules body st) := by
  intro h
  obtain ⟨_, _, _, hs⟩ := ForspITree.mayBlock_iff.mp h
  exact Forsp.not_stuck hs

theorem tree_not_divergent (f : A ⟶ B) (hb : Relabel f.erase body) (z : Realization A) :
    ¬ ForspITree.MayDiverge (Forsp.graph handler) (ForspITree.code rules body z.store) := by
  intro h
  exact Partial.empty_iff_diverges.mpr (ForspITree.mayDiverge_iff.mp h) _
    ((transport_iff f hb z _).mpr rfl)

end Silmaril.Calculi.ForspTypedCategory
