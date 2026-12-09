module

public import Silmaril.Cerberus.Bmc.InitializedPointers.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.InitializedThreads

open Core Preexec PreexecCat CoreVariadic

variable {σ : Type} {M : MemoryModel} {a : Type} {param : ScalarParamInit.Parameter}
  {input : ScalarParamInit.ScalarInputs param} {keys : CoreDirectData.InputKeys} {e : E M a}

def bodyPlan (p : InitializedCandidate.Profile σ param input keys e) : Plan σ :=
  p.body.generated.val.body.plan

def source (p : InitializedCandidate.Profile σ param input keys e) : SourceInput σ :=
  (bodyPlan p).sourceInput (CoreDirectData.candidates p.body.generated.val.data)

/-- Use the very same shifted tag as source partition/order filtering. The
finite vertex supplies the lookup key, not the thread number. -/
def ordinaryTag (p : InitializedCandidate.Profile σ param input keys e) (i : Vertex p.body.metadata.preexec) : Nat :=
  (source p).threadOf (actionId p.body.metadata.preexec i)

/-- Source flags remain supplied; ordinary thread tags do not. -/
structure Flags (p : InitializedCandidate.Profile σ param input keys e) where
  wholeWriteUnspecified : Vertex p.body.metadata.preexec → Bool
  indexedWriteUnspecified : Vertex p.body.metadata.preexec → Vertex p.body.metadata.preexec → Bool

def observations {p : InitializedCandidate.Profile σ param input keys e}
    {env : InitializedPointers.Snapshot} {t : InitializedPointers.TargetInt}
    (c : InitializedPointers.Projection p env t) (flags : Flags p) : InitializedCandidate.Inputs p :=
  c.inputs ⟨ordinaryTag p, flags.wholeWriteUnspecified, flags.indexedWriteUnspecified⟩

/-- Checked location and layout, with the previous initialized script and
scalar-value contract unchanged. -/
def script {p : InitializedCandidate.Profile σ param input keys e}
    {env : InitializedPointers.Snapshot} {t : InitializedPointers.TargetInt}
    (c : InitializedPointers.Projection p env t) (v : σ) (flags : Flags p) : Option Silmaril.Logic.Smt.Script :=
  p.script v (observations c flags)

end Silmaril.Cerberus.Bmc.InitializedThreads
