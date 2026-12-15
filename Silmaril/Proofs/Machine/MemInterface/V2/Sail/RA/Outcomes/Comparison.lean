module

public import Silmaril.Machine.MemInterface.V2.Sail.RA.Outcomes.Defs

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.RA.Proofs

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
        (fun es s => project es s.memory)) p ⊆ outcomes addr m keep project p := by
  intro o ho
  obtain ⟨es, v, h, ⟨empty, ok⟩, eq⟩ := (Observation.mem_instructions ..).mp ho
  obtain ⟨s, run, mem⟩ := RA.of_tso h empty
  apply (Observation.mem_instructions ..).mpr
  exact ⟨es, s, run, mem ▸ ok, mem ▸ eq⟩

theorem sc_subset (addr : ι → BitVec 64) (m : Mem)
    (keep : List (XEvent Thread) → Mem → Prop) (project : List (XEvent Thread) → Mem → O)
    (p : PProgram ι UInt8 X86FenceKind) :
    Observation.handler Observation.sc addr m (.instructions keep project) p ⊆
      outcomes addr m keep project p := by
  intro o ho
  obtain ⟨es, v, h, ok, eq⟩ := (Observation.mem_instructions ..).mp ho
  obtain ⟨s, run, mem⟩ := RA.of_sc h
  apply (Observation.mem_instructions ..).mpr
  exact ⟨es, s, run, mem ▸ ok, mem ▸ eq⟩

/-- The actual restricted handler agrees with syntax inclusion even for
complete views that inspect the provenance or the full tick list. -/
theorem noFence_complete (addr : ι → BitVec 64) (s : State Thread)
    (keep : List Observation.Tick → State Thread → Prop)
    (project : List Observation.Tick → State Thread → O) :
    Observation.handler noFenceBackend addr s (.complete keep project) =
      Observation.handler backend addr s (.complete keep project) ∘ Observation.includeNoFence := by
  funext p
  exact Set.ext fun _ => exists_congr fun zs => exists_congr fun v =>
    and_congr_left fun _ => ByteWhile.noFence_complete addr p handler noEnv s zs v

end Silmaril.Machine.MemInterface.V2.Sail.RA.Proofs
