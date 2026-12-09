module

public import Silmaril.Cerberus.Bmc.WitnessSmt.Defs
public import Silmaril.Cerberus.Bmc.GenericExtraction.Defs

/-! Connect the finite witness search to supplied guarded Preexec actions. -/

@[expose] public section
namespace Silmaril.Cerberus.Bmc.PreexecSmt

open Cat ConcreteRC11 Preexec PreexecCat

variable {σ : Type} {p : Preexecution σ}

/-- Metadata indexed by the existing Preexec carrier. Candidate kinds and other
set classifications come from `event`; relation and guard inputs come from Preexec. -/
structure Metadata (p : Preexecution σ) where
  event : Vertex p → Event
  sameLoc : Matrix (ids p).length
  value : BaseWitness.ValueFacts (ids p).length

def Metadata.candidate (m : Metadata p) (w : WitnessSmt.Choices (ids p).length) :
    Candidate (ids p).length := ⟨m.event, m.sameLoc, w.rf, w.clock, m.value⟩

/-- The ConcreteRC11 initial-thread check depends only on the metadata. -/
def Metadata.checkPartition (m : Metadata p) : Bool :=
  (m.candidate ⟨id, fun _ => 0⟩).checkPartition p

def Metadata.fixed (m : Metadata p) (v : σ) : WitnessSmt.Fixed (ids p).length :=
  let η := PreexecCat.toEnv p v ⟨fun _ => true, fun _ _ => false, fun _ _ _ => false⟩
  ⟨m.event, η.active, m.sameLoc, m.value, η.rel⟩

def Metadata.script (m : Metadata p) (v : σ) : Silmaril.Logic.Smt.Script :=
  WitnessSmt.script (m.fixed v)

end Silmaril.Cerberus.Bmc.PreexecSmt
