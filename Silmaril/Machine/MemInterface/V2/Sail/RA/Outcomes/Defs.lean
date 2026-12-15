module

public import Silmaril.Machine.MemInterface.V2.Sail.RA.Thms
public import Silmaril.Machine.MemInterface.V2.Sail.Observation.Thms

/-! Use the same WHILE lowering, scheduler, filters and projections as SC and TSO. -/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.RA

open V2.X86 Silmaril.X86.MemoryModel.Tso
open While (Thread)

def backend : Observation.Backend X86FenceKind (State Thread) where
  run := (While.program x86Interface).run handler noEnv
  control := (While.program x86Interface).schedule
  memory := Control.memory Step noEnv
  factors := RA.factors _

def noFenceBackend : Observation.Backend PEmpty (State Thread) where
  run := (While.program noFenceInterface).run (Control.restrict noFenceToX86 handler) noEnv
  control := ((While.program noFenceInterface).map noFenceToX86).schedule
  memory := Control.memory Step noEnv
  factors := by rw [← Control.Program.run_map]; exact RA.factors _

universe u

/-- Complete executions, filtered and projected through the common
instruction word and final byte memory. -/
def outcomes {ι : Type} {O : Type u} (addr : ι → BitVec 64) (m : Mem)
    (keep : List (XEvent Thread) → Mem → Prop) (project : List (XEvent Thread) → Mem → O) :
    Silmaril.Semantics.While.PProgram ι UInt8 X86FenceKind → Set O :=
  Observation.handler backend addr (initial m)
    (.instructions (fun es s => keep es (finalMem s)) (fun es s => project es (finalMem s)))

end Silmaril.Machine.MemInterface.V2.Sail.RA
