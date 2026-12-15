module

public import Silmaril.Machine.MemInterface.V2.Sail.RaceLadder.Defs
public import Silmaril.Machine.MemInterface.V2.Sail.RaceUB.StoreBuffering.Defs

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.RaceLadder.StoreBuffering

open Silmaril.X86.MemoryModel.Tso
open RaceUB.StoreBuffering (scheduler start)

/-- The existing shared WHILE program and returned-byte projection, with WW-only UB. -/
def ww (b : Model) : BehSet (List UInt8) :=
  outcomes Litmus.zeroMem (· = .skip) (fun _ es _ => es.flatMap Sail.StoreBuffering.loaded)
    (Checked b .writesOnly scheduler start)

end Silmaril.Machine.MemInterface.V2.Sail.RaceLadder.StoreBuffering
