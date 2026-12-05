module

public import Silmaril.Cerberus.Bmc.CoreVariadic.Thms
public import Silmaril.Cerberus.Bmc.ScalarRfScript.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.DirectScalarCandidate

open CoreAdapter (child)
open CoreVariadic Preexec PreexecCat
open Silmaril.Cerberus.Core

/-- An actual strict generation receipt, not a caller-supplied carrier. -/
structure Profile (σ : Type) (keys : CoreDirectData.InputKeys) {M : MemoryModel} {a : Type} (e : E M a) where
  generated : DirectGenerated σ
  checked : generateDirect keys e = some generated

def compile (σ : Type) {M : MemoryModel} {a : Type} (keys : CoreDirectData.InputKeys) (e : E M a) :
    Option (Profile σ keys e) :=
  match h : generateDirect keys e with
  | none => none
  | some g => some ⟨g, h⟩

variable {σ : Type} {M : MemoryModel} {a : Type} {keys : CoreDirectData.InputKeys} {e : E M a}

def Profile.metadata (p : Profile σ keys e) : CoreActionMetadata.Generated σ :=
  p.generated.metadata p.checked

def Profile.table (p : Profile σ keys e) : CopyTable p.metadata p.generated.val.data :=
  p.generated.copyTable p.checked

/-- External observations on the generated carrier. None is inferred from
pointer keys, action IDs, or the generator's fork layout. -/
structure Inputs (p : Profile σ keys e) where
  sites : ScalarRfSmt.Sites (ids p.metadata.preexec).length
  thread : Vertex p.metadata.preexec → ConcreteRC11.Thread
  sameLoc : Cat.Matrix (ids p.metadata.preexec).length
  wholeWriteUnspecified : Vertex p.metadata.preexec → Bool
  indexedWriteUnspecified : Cat.Matrix (ids p.metadata.preexec).length

/-- Roles, activity and structural relations come from the checked carrier.
Only the two source flags of the incoming `ValueFacts` are used by the scalar
blocks; the remaining fields are replaced by the gate or decoded values. -/
def Profile.fixed (p : Profile σ keys e) (v : σ) (obs : Inputs p) : WitnessSmt.Fixed (ids p.metadata.preexec).length :=
  ScalarRfSmt.onPreexec p.metadata v obs.thread obs.sameLoc
    ⟨obs.wholeWriteUnspecified, obs.indexedWriteUnspecified, fun _ => false, fun _ => none, fun _ _ => false⟩

def Profile.script (p : Profile σ keys e) (v : σ) (obs : Inputs p) : Silmaril.Logic.Smt.Script :=
  ScalarRfScript.script p.table obs.sites (p.fixed v obs)

/-- The exact admitted store operand: the right action is the symbolic RHS
of a same-rank direct load/store link, with the binder checked by `Link`.
The edge records its actual left and right source occurrence IDs. -/
def StoreMotif (keys : CoreDirectData.InputKeys) (src dst : Occurrence M a) (edge : ActionId × ActionId) : Prop :=
  ∃ (p : CoreAdapter.Path) (s : Sym) (l r : E M a), CoreDirectData.Link keys s l r ∧
    src ∈ occurrences (child p 0) l ∧ src.1 = child p 0 ∧
    dst ∈ occurrences (child p 1) r ∧ dst.1 = child p 1 ∧
    edge = (pathId (child p 0), pathId (child p 1))

end Silmaril.Cerberus.Bmc.DirectScalarCandidate
