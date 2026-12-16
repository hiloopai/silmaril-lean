module

public import Silmaril.Calculi.CompiledInstitution.Exits.Images
import Silmaril.Proofs.Calculi.CompiledInstitution.Exits.Entry

/-! The numbered graph image is strictly smaller than the tree image.
This is a syntactic distinction even when all models agree. -/

@[expose] public section
namespace Silmaril.SSA.CompiledInstitution.Exits

open _root_.SSA (Sig Rgn Ren)
open Isotope.LambdaSSA.Region (sequence)

variable {S : Sig} {j : Interface S}

theorem graph_entry (r : graph.image S j) :
    ∃ x body next, r.val = sequence (.let₁ x body) next :=
  Proofs.graph_entry r

/-- Insert one immediately returning iteration before a tree. -/
def entryLoop (r : tree.Raw S j) : Rgn S j.1 j.2 :=
  .let_ (.iter .unit (.inl .unit)) ((tree.nest r).ren Ren.wk)

theorem entryLoop_eqv (r : tree.Raw S j) : Rgn.Eqv (entryLoop r) (tree.nest r) :=
  Proofs.entryLoop_eqv (tree.nest r)

theorem entryLoop_returns (M : Model S) (r : tree.Raw S j) :
    returns M j.1 (tree.emit (j := j) (entryLoop r)) = returns M j.1 (tree.emit r) :=
  (tree.adequate M _ r).mpr (M.interp.sound_lab (entryLoop_eqv r))

theorem entryLoop_not_graph (r : tree.Raw S j) :
    tree.emit (j := j) (entryLoop r) ∉ graph.image S j := by
  intro h
  obtain ⟨x, body, next, bad⟩ := graph_entry ⟨_, h⟩
  cases bad

/-- There is a tree even at an empty exit context. -/
def noReturn (S : Sig) (j : Interface S) : Rgn S j.1 j.2 :=
  .let_ (.iter .unit (.inr .unit)) (.abort (.var .z))

theorem graph_proper (S : Sig) (j : Interface S) : graph.image S j ⊂ tree.image S j :=
  Set.ssubset_iff_subset_ne.mpr ⟨graph_subset S j, fun h =>
    entryLoop_not_graph (j := j) (noReturn S j) (h.symm ▸ (tree.side (entryLoop (noReturn S j))).property)⟩

end Silmaril.SSA.CompiledInstitution.Exits
