module

public import Silmaril.Logic.Lem.Recursion.Structural.Thms
public import Silmaril.Logic.Lem.Recursion.Tail.Thms
public import Silmaril.Logic.Lem.Recursion.WellFounded.Thms

/-! # Checked admission of recursive definitions to the total Core -/

public section

namespace Silmaril.Logic.Lem.Recursion.Group

open Core

variable {I : TypeModel} {n k : Nat} {F : Fragment} {S : Signature n k} (g : Group F S)

/-- A total, executable Core model for a checked group. -/
@[expose] def checkedExtend (h : g.structural = true) (M : Model F) : Model (F.sum S.fragment) :=
  M.sum (S.model (g.evalStructural h M))

theorem checkedExtend_eq (h : g.structural = true) (M : Model F) :
    g.checkedExtend h M = g.extend M (g.structural_total h M) :=
  congrArg (fun f => M.sum (S.model f)) (funext (g.evalStructural_eq h M))

theorem checkedExtend_valid (h : g.structural = true) (M : Model F) :
    g.Valid (g.checkedExtend h M) := by
  rw [checkedExtend_eq]
  exact g.extend_valid M (g.structural_total h M)

/-- Any linked group passing the checker has a unique model of the lowered
equations over each interpretation of the old fragment. -/
theorem structural_expansion (h : g.structural = true) (M : Model F) :
    ∃! N, N.reduct Hom.left = M ∧ g.Valid N := by
  let total := g.structural_total h M
  exact ⟨g.extend M total, ⟨rfl, g.extend_valid M total⟩,
    fun N hn => g.extend_unique N M total hn.1 hn.2⟩

end Silmaril.Logic.Lem.Recursion.Group
