module

public import Silmaril.Wasm.Execution.MemRep.Machine.Defs
public import Silmaril.Wasm.Execution.MemRep.Thms
public import Silmaril.Machine.Memory.Agrees.Thms
public import Silmaril.Machine.Memory.Footprint.Defs
public import Silmaril.Prelude.Footprint.Interval.Defs
import Silmaril.Proofs.Wasm.Execution.MemRepMachine

/-! Machine observations of a lawful Wasm memory. The extent guard is essential even for
a dense footprint, since a machine read of length zero succeeds at every address. -/

public section

namespace Silmaril.Wasm.Execution

namespace MemRep

variable {R : Type} [MemRep R] [LawfulMemRep R]

theorem readByte?_toMachine (m : R) (i : Nat) :
    (toMachine m).readByte? i = (toBytes m).data[i]? :=
  Proofs.Wasm.Execution.MemRepMachine.readByte?_toMachine m i

/-- The byte point has no holes below the Wasm size and no cells at or above it. -/
theorem exactSupport_toMachine (m : R) :
    Machine.Memory.ExactSupport (Footprint.ofInterval ⟨0, size m⟩) (toMachine m).point :=
  Proofs.Wasm.Execution.MemRepMachine.exactSupport_toMachine m

/-- Equality observes bytes regardless of the representation or its internal layout. -/
theorem toMachine_eq_iff {S : Type} [MemRep S] [LawfulMemRep S] (m : R) (m' : S) :
    toMachine m = toMachine m' ↔ toBytes m = toBytes m' :=
  Proofs.Wasm.Execution.MemRepMachine.toMachine_eq_iff m m'

/-- Ordered byte observations, including bounds failure. -/
theorem readBytes_eq_machine (m : R) (s : Span) :
    (readBytes m s.start s.length).map (fun b => b.data.toList) =
      if s.Fits (size m) then (toMachine m).readBytes? s.start s.length else none :=
  Proofs.Wasm.Execution.MemRepMachine.readBytes_eq_machine m s

/-- The entire little-endian bit vector or failure for the requested width. -/
theorem load_eq_machine (m : R) (s : Span) :
    load m s.start s.length =
      if s.Fits (size m) then ((toMachine m).readPacked? s).map PackedNat.toBitVec
      else none :=
  Proofs.Wasm.Execution.MemRepMachine.load_eq_machine m s

end MemRep

/-- A tree client can observe the same memory directly with the checked byte reader. -/
theorem KMem.toMachine_eq_ofReader (m : KMem) :
    MemRep.toMachine m = Machine.Memory.ofReader m.t.get? :=
  Proofs.Wasm.Execution.MemRepMachine.toMachine_eq_ofReader m

end Silmaril.Wasm.Execution
