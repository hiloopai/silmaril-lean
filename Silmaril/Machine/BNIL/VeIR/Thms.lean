module

public import Silmaril.Machine.BNIL.VeIR
public import Silmaril.Machine.BNIL.VeIRFuel
import Silmaril.Proofs.Machine.BNIL.Simulation
import Silmaril.Proofs.Machine.BNIL.Admission

public section

namespace Silmaril.Machine.BNIL.VeIR
open VeIRCore (VeIRModule exec decodeWire expectedSnapshot)
open Silmaril.Proofs.Machine.BNIL

variable {p : Program} {layout : MemoryLayout} {calls : List Invocation}
  {cap sourceFuel fuel : Nat} {m : VeIRModule} {result : RunResult} {msg : String}

/-- A sufficient static criterion for the lowering to succeed. The labels
    cover the finite expansion of every reachable call site, including
    both successors of branches. There is no execution premise. -/
theorem lower_of_checks {c : Plan.Config}
    (layout : c.layout.valid = true) (calls : c.calls.length < 2^55)
    (arena : c.size < 2^60) (program : c.p.validate = .ok ()) (sites : Plan.checkSites c = true)
    (unique : ("entry" :: (Plan.graph c).map Prod.fst).Nodup) :
    ∃ m, lower c.p c.layout c.calls c.capacity = .ok m :=
  Simulation.translate_of_labels layout calls arena program sites unique

/-- Successful BNIL runs, with sufficient trace space and target fuel,
    have the same returns, byte-by-byte initialization and ordered events. -/
theorem runInvocations_ok (lowered : VeIR.lower p layout calls cap = .ok m)
    (source : runInvocations p layout calls {} sourceFuel = .ok result)
    (room : result.state.trace.size ≤ cap)
    (budget : VeIR.fuelBound m calls sourceFuel ≤ fuel) :
    (exec m fuel >>= decodeWire layout calls cap) =
      .ok (false, result.returns, expectedSnapshot layout result.state.memory, result.state.trace) :=
  Simulation.runInvocations_ok lowered source room budget

/-- BNIL discards the state on exceptions. For a semantic trap the wire
    decodes successfully with its flag set. The other fields are unspecified. -/
theorem runInvocations_trap (lowered : VeIR.lower p layout calls cap = .ok m)
    (source : runInvocations p layout calls {} sourceFuel = .error msg)
    (semantic : msg ≠ "instruction budget exhausted")
    (room : calls.length * sourceFuel ≤ cap)
    (budget : VeIR.fuelBound m calls sourceFuel ≤ fuel) :
    ∃ returns bytes events,
      (exec m fuel >>= decodeWire layout calls cap) = .ok (true, returns, bytes, events) :=
  Simulation.runInvocations_trap lowered source semantic room budget

/-- A sufficient static trace capacity for successful runs and traps. -/
theorem trace_bound (lowered : VeIR.lower p layout calls cap = .ok m)
    (source : runInvocations p layout calls {} sourceFuel = .ok result) :
    result.state.trace.size ≤ calls.length * sourceFuel :=
  Simulation.trace_bound lowered source

/-- At any budget, the only possible failure is instruction exhaustion.
    Every sufficient budget returns the same decodable wire. -/
theorem successful_wire (lowered : VeIR.lower p layout calls cap = .ok m)
    (source : runInvocations p layout calls {} sourceFuel = .ok result)
    (room : result.state.trace.size ≤ cap) :
    ∃ words, (∀ budget ≥ VeIR.fuelBound m calls sourceFuel, exec m budget = .ok words) ∧
      (∀ budget, exec m budget = .ok words ∨
        exec m budget = .error "VeIR instruction budget exhausted") ∧
      decodeWire layout calls cap words =
        .ok (false, result.returns, expectedSnapshot layout result.state.memory, result.state.trace) :=
  Simulation.successful_wire lowered source room

/-- The same exclusion of modeled LLVM errors holds on a trapping run. -/
theorem trap_wire (lowered : VeIR.lower p layout calls cap = .ok m)
    (source : runInvocations p layout calls {} sourceFuel = .error msg)
    (semantic : msg ≠ "instruction budget exhausted")
    (room : calls.length * sourceFuel ≤ cap) :
    ∃ words, (∀ budget ≥ VeIR.fuelBound m calls sourceFuel, exec m budget = .ok words) ∧
      (∀ budget, exec m budget = .ok words ∨
        exec m budget = .error "VeIR instruction budget exhausted") ∧
      ∃ returns bytes events, decodeWire layout calls cap words = .ok (true, returns, bytes, events) :=
  Simulation.trap_wire lowered source semantic room

end Silmaril.Machine.BNIL.VeIR
