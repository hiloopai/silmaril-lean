module

public import Silmaril.Machine.MemInterface.V2.Sail.RA.Litmus.Thms
public import Silmaril.Machine.MemInterface.V2.Sail.RaceUB.RA.Thms

/-! # The two race policies on the existing shared WHILE litmus -/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.RaceUB.StoreBuffering

open V2.X86 Silmaril.X86.MemoryModel.Tso
open Sail.StoreBuffering (address program loaded)

abbrev scheduler := While.program x86Interface

/-- The existing shared WHILE store-buffering program, with its original layout. -/
def start : While.Code x86Interface := ByteWhile.parallel (ByteWhile.x86 address) program

/-- Only the load replies survive projection. Require control to reach skip. -/
def outcomes (policy : Policy) : Set (List UInt8) :=
  {xs | ∃ es u, Runs policy scheduler start .skip Litmus.zeroMem es u ∧ es.flatMap loaded = xs}

abbrev raOutcomes := RA.Litmus.sbOutcomes program

end Silmaril.Machine.MemInterface.V2.Sail.RaceUB.StoreBuffering
