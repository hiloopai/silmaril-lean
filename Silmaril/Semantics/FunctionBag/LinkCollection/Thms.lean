module

public import Silmaril.Semantics.FunctionBag.LinkCollection.Defs
public import Silmaril.Semantics.FunctionBag.Thms
import Silmaril.Semantics.Linking.Relational.Thms

@[expose] public section
namespace Silmaril.Semantics.FunctionBag.LinkCollection

variable {ABI Effect Place Body Residual : Type} [DecidableEq ABI] [DecidableEq Effect]
variable {policy : LinkPolicy ABI Effect Place}
variable {left right out : PackedBag ABI Effect Body Residual}

/-- Witness proposals form a pointwise powerset. The admissible output relations
form an interval with the entire witnessed graph as top. -/
theorem functionBag_lattices (policy : LinkPolicy ABI Effect Place) (Body Residual : Type) :
    Nonempty (CompleteLattice (Proposals policy Body Residual) ×
      CompleteLattice (AdmissibleLinks policy Body Residual)) := ⟨⟨inferInstance, inferInstance⟩⟩

theorem binaryLinkOf_mono : Monotone (binaryLinkOf (policy := policy) (Body := Body) (Residual := Residual)) :=
  fun _ _ h _ ⟨valid, linked⟩ => ⟨valid, Linking.Relational.ofWitnesses_mono _ h linked⟩

theorem binaryLinkOf_le (proposals : Proposals policy Body Residual) :
    binaryLinkOf proposals ≤ binaryLink policy := binaryLinkOf_mono le_top

/-- Exactly the outputs of flattening a landed witness at a valid combined cut. -/
theorem binaryLink_iff : ((left, right), out) ∈ binaryLink policy ↔
    (left.1.append right.1).Valid ∧ ∃ w : LinkWitness (left.1.append right.1) policy,
      out = ⟨w.flatten, w.flattenBag (appendBags left.2 right.2)⟩ :=
  ⟨fun ⟨valid, w, _, eq⟩ => ⟨valid, w, eq⟩,
    fun ⟨valid, w, eq⟩ => ⟨valid, w, Set.mem_univ _, eq⟩⟩

theorem binaryLink_output_valid (h : ((left, right), out) ∈ binaryLink policy) : out.1.Valid := by
  obtain ⟨valid, w, rfl⟩ := binaryLink_iff.mp h
  exact w.flatten_valid valid

end Silmaril.Semantics.FunctionBag.LinkCollection
