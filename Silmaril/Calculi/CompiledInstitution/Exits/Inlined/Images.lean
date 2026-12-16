module

public import Silmaril.Calculi.CompiledInstitution.Exits.Inlined.Comparison
public import Silmaril.Calculi.CompiledInstitution.Exits.Separation
public import Silmaril.Calculi.CompiledInstitution.Exits.Indexed

/-! Exact compilation and observational coverage after signature substitution. -/

@[expose] public section
namespace Silmaril.SSA.CompiledInstitution.Exits.Inlined

open CalculusInstitution
open _root_.SSA (Sig Rgn)
open _root_.SSA.Indexed (Dialect)
open Calculi.SSABridge (recordRegion)

variable {P Q : Presentation} {S T : Sig} {j : Interface S}

theorem image_subset (h : ∀ S j, P.image S j ⊆ Q.image S j) (S : Sig) :
    image P S ⊆ image Q S := by
  rintro _ ⟨⟨X, f, j, a, b⟩, rfl⟩
  exact (inline Q ⟨X, f, ⟨j, ⟨_, h X j (P.side a).property⟩, ⟨_, h X j (P.side b).property⟩⟩⟩).down.property

theorem image_eq (h : ∀ S j, P.image S j = Q.image S j) (S : Sig) : image P S = image Q S :=
  Set.Subset.antisymm (image_subset (fun X j => (h X j).subset) S)
    (image_subset (fun X j => (h X j).symm.subset) S)

theorem graph_image (S : Sig) : image graph S = image strictTree S :=
  image_eq Exits.graph_image S

theorem indexedTree_image (d : Dialect) (S : Sig) : image (indexedTree d) S = image tree S :=
  image_eq (Exits.indexedTree_image d) S

theorem indexedGraph_image (d : Dialect) (S : Sig) : image (indexedGraph d) S = image graph S :=
  image_eq (Exits.indexedGraph_image d) S

theorem graph_entry (y : Target graph S) :
    ∃ a k W, y.down.val.lhs = .cfg (.let₁ a k) 1 W := by
  obtain ⟨p, rfl⟩ := onto graph S y
  obtain ⟨a, k, next, h⟩ := Exits.graph_entry (graph.side p.equation.lhs)
  exact ⟨_, _, _, congrArg (Isotope.LambdaSSA.Region.mapInstr (opcode p.link)) h⟩

def loopEquation (S : Sig) (j : Interface S) : Equation tree.language S :=
  ⟨j, entryLoop (j := j) (noReturn S j), noReturn S j⟩

/-- Even changing the local vocabulary cannot turn a tree with this
entry shape into a graph output. -/
theorem loop_not_graph (S : Sig) (j : Interface S) :
    spell tree (loopEquation S j).native ∉ image graph S := by
  rw [spell_native]; intro h
  obtain ⟨a, k, W, bad⟩ := graph_entry ⟨⟨_, h⟩⟩
  cases bad

theorem graph_proper (S : Sig) : image graph S ⊂ image tree S :=
  Set.ssubset_iff_subset_ne.mpr ⟨image_subset graph_subset S, fun h =>
    loop_not_graph S ([], []) (h.symm ▸ (compile tree (loopEquation S ([], [])).native).down.property)⟩

theorem flatten_returns (f : SigMap S T) (r : Rgn S j.1 j.2) (M : Model T) :
    returns M (f.ctx j.1) ((graph.emit (j := j) r.strict.erase).mapInstr (opcode f)) =
      returns M (f.ctx j.1) ((tree.emit (j := j) r).mapInstr (opcode f)) := by
  rw [erase_emit]
  exact (adequate f M r.strict.rgn.tr r.tr).mpr ((M.restrict f).interp.sound_lab r.strict_eqv)

end Silmaril.SSA.CompiledInstitution.Exits.Inlined
