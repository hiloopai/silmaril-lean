module

public import Silmaril.Machine.MemInterface.V2.Sail.RA.Outcomes.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RA.Outcomes.Comparison

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.RA

open V2.X86 Silmaril.X86.MemoryModel.Tso
open While (Thread)
open Silmaril.Semantics.While (PProgram)

universe u
variable {ι : Type} {O : Type u}

/-- Drained TSO outcomes embed for every common filter and projection. -/
theorem tso_subset (addr : ι → BitVec 64) (m : Mem)
    (keep : List (XEvent Thread) → Mem → Prop) (project : List (XEvent Thread) → Mem → O)
    (p : PProgram ι UInt8 X86FenceKind) :
    Observation.handler Observation.tso addr (xembed m)
      (.instructions (fun es s => (∀ t, s.buffer t = []) ∧ keep es s.memory)
        (fun es s => project es s.memory)) p ⊆ outcomes addr m keep project p :=
  Proofs.tso_subset addr m keep project p

theorem sc_subset (addr : ι → BitVec 64) (m : Mem)
    (keep : List (XEvent Thread) → Mem → Prop) (project : List (XEvent Thread) → Mem → O)
    (p : PProgram ι UInt8 X86FenceKind) :
    Observation.handler Observation.sc addr m (.instructions keep project) p ⊆
      outcomes addr m keep project p :=
  Proofs.sc_subset addr m keep project p

/-- The actual restricted handler agrees with syntax inclusion even for
complete views that inspect the provenance or the full tick list. -/
theorem noFence_complete (addr : ι → BitVec 64) (s : State Thread)
    (keep : List Observation.Tick → State Thread → Prop)
    (project : List Observation.Tick → State Thread → O) :
    Observation.handler noFenceBackend addr s (.complete keep project) =
      Observation.handler backend addr s (.complete keep project) ∘ Observation.includeNoFence :=
  Proofs.noFence_complete addr s keep project

end Silmaril.Machine.MemInterface.V2.Sail.RA
