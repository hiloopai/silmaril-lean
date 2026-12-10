module

public import Silmaril.Machine.MemInterface.Logged.Regions.X86.Defs
public import Silmaril.Machine.MemInterface.Logged.Regions.Thms
public import Silmaril.Machine.MemInterface.Logged.Byte.Thms
import Silmaril.Proofs.Machine.MemInterface.Logged.Regions.X86.Flush

/-! # Finite x86 request schedules with independent flushes -/

public section

namespace Silmaril.Machine.MemInterface.Logged.Regions.X86

open V2.Free V2.X86 V2.X86.Bridge Silmaril.X86.MemoryModel.Tso

variable {Tid Y : Type} [DecidableEq Tid]

theorem flushes (ps : Tid → FreeI x86Interface Y) {s s' : XState Tid} (h : XFlushes s s') :
    Trace.Runs Independent (ps, s) [] (ps, s') :=
  Proofs.flushes ps h

/-- Arbitrary buffers at both ends. Both schedulers allow independent flushes. -/
theorem runs_iff {x y : (Tid → FreeI x86Interface Y) × XState Tid} {es} :
    Trace.Runs Independent x es y ↔ Trace.Runs Weak x es y :=
  Proofs.runs_iff

/-- SC embeds with all buffers empty at the compared cuts. Intermediate stores enqueue. -/
theorem of_sc {x y : (Tid → FreeI x86Interface Y) × Mem} {es}
    (run : Trace.Runs (Interleaving.Step (I := x86Interface) scHandler) x es y) :
    Trace.Runs Independent (x.1, xembed x.2) es (y.1, xembed y.2) :=
  runs_iff.mpr (withSilent (Interleaving.sc_to_tso run))

end Silmaril.Machine.MemInterface.Logged.Regions.X86
