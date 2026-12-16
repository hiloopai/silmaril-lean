module

public import Silmaril.Calculi.CompiledInstitution.Exits.Images
public import Silmaril.SSA.IndexedKrishnaswami.Program

/-! The indexed expression and block spellings preserve the respective
literal compiler images, including the program's supplied dominance tree. -/

@[expose] public section
namespace Silmaril.SSA.CompiledInstitution.Exits

open CategoryTheory Logic.Institution
open _root_.SSA (Sig)
open _root_.SSA.Indexed (Dialect Flat expansion)

universe u

def indexedTree (d : Dialect) : Presentation :=
  ⟨fun S j => _root_.SSA.Indexed.Region d S j.1 j.2, fun a => a.expand⟩

def indexedGraph (d : Dialect) : Presentation :=
  ⟨fun S j => Flat d S j.1 j.2, fun g => g.der.reg g.expand.prog⟩

theorem indexedTree_image (d : Dialect) (S : Sig) (j : Interface S) :
    (indexedTree d).image S j = tree.image S j := by
  apply Set.Subset.antisymm
  · rintro _ ⟨a, rfl⟩; exact ⟨(indexedTree d).nest a, rfl⟩
  · rintro _ ⟨a, rfl⟩; exact ⟨_, congrArg (tree.emit (j := j)) (_root_.SSA.Indexed.Region.expand_quote d a)⟩

theorem indexedGraph_image (d : Dialect) (S : Sig) (j : Interface S) :
    (indexedGraph d).image S j = graph.image S j := by
  apply Set.Subset.antisymm
  · rintro _ ⟨g, rfl⟩; exact ⟨Flat.expand g, rfl⟩
  · rintro _ ⟨g, rfl⟩; exact ⟨_, congrArg (graph.emit (j := j)) (Flat.expand_quote d g)⟩

/-- Keep the dialect's raw ambient profiles. The kernel is taken after
compilation, so identical source expansion is sufficient but unnecessary. -/
noncomputable def indexedTrees (d : Dialect) :
    (show CoIns from ⟨_, expansion d ⋙ (indexedTree d).quotient.{u}.institution⟩) ≅
    (show CoIns from ⟨_, expansion d ⋙ tree.target.{u}.institution⟩) :=
  IndexedProducts.coInsIso (Functor.isoWhiskerLeft (expansion d)
    ((indexedTree d).iso ≪≫ imageIso (indexedTree_image d)))

noncomputable def indexedGraphs (d : Dialect) :
    (show CoIns from ⟨_, expansion d ⋙ (indexedGraph d).quotient.{u}.institution⟩) ≅
    (show CoIns from ⟨_, expansion d ⋙ graph.target.{u}.institution⟩) :=
  IndexedProducts.coInsIso (Functor.isoWhiskerLeft (expansion d)
    ((indexedGraph d).iso ≪≫ imageIso (indexedGraph_image d)))

end Silmaril.SSA.CompiledInstitution.Exits
