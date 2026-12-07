module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ExactRf.Semantics.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ExactRf.Semantics

/-- Interpret a local witness in installed Event order. A caller must relate
its bijection to the actual occurrence map; this function does not derive it
from either the numeric ordering or the model. -/
def reindexWitness {n : Nat} (e : Event ≃ Fin n) (w : BaseWitness.Witness n) :
    BaseWitness.Witness Branch.Rows :=
  ⟨fun i => w.kind (e i), fun i j => w.sameLoc (e i) (e j),
    fun i => e.symm (w.rfInv (e i)), fun i => w.clock (e i),
    ⟨fun i => w.value.wholeWriteUnspecified (e i),
      fun i j => w.value.indexedWriteUnspecified (e i) (e j),
      fun i => w.value.readSpecified (e i), fun i => w.value.integerRange (e i),
      fun i j => w.value.readEqIndexed (e i) (e j)⟩⟩

theorem reindex_selector_iff {n : Nat} (e : Event ≃ Fin n) (w : BaseWitness.Witness n) (r s : Event) :
    (reindexWitness e w).rfInv r = s ↔ w.rfInv (e r) = e s :=
  Equiv.symm_apply_eq e

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ExactRf.Semantics
