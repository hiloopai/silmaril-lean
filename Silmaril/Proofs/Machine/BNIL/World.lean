module

public import Silmaril.Machine.BNIL.VeIRConfig
public import Silmaril.Proofs.Machine.BNIL.Bytes
public import Silmaril.Proofs.Machine.BNIL.Trace

@[expose] public section

namespace Silmaril.Proofs.Machine.BNIL.Simulation

open Silmaril.Machine.BNIL VeIR.Plan

/-- The observable arena prefix between operations. Pending invocation
    returns are unconstrained until the corresponding caller completes. -/
structure World (c : Config) (h : Heap) (state : State) (rets : List UInt64) : Prop where
  flag : h 0 = some 0
  results : ∀ i v, rets[i]? = some v → h (1 + i) = some v
  bytes : BytesAt h c.byteBase c.layout state.memory
  trace : TraceAt h c.count c.capacity c.calls state.trace

end Silmaril.Proofs.Machine.BNIL.Simulation
