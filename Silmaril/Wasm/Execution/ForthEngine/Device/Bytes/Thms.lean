module

public import Silmaril.Wasm.Execution.ForthEngine.Device.Bytes.Defs
public import Silmaril.Wasm.Binary.Core.Decode
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Device.Bytes.Correct

/-! # Emission and Core decoding of the stateful dictionary -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Device

/-- Every emitted binary encodes the original module in the Core grammar. -/
theorem emit_sound {n : Nat} {bs : ByteArray} (h : emit n = .ok bs) :
    valid n ∧ Binary.Core.Encodes bs.data.toList (module n) := Bytes.Proofs.sound h

/-- All capacities through 2³⁰ cells fit the production encoder's operand,
function and section limits. This concerns serialization, before allocation. -/
theorem emit_complete {n : Nat} (hn : valid n) : ∃ bs, emit n = .ok bs :=
  Bytes.Proofs.complete hn

theorem emit_ok_iff (n : Nat) : (∃ bs, emit n = .ok bs) ↔ valid n :=
  ⟨fun ⟨_, h⟩ => (emit_sound h).1, emit_complete⟩

/-- The executable Core decoder recovers exactly the module used in the
execution proofs. Neither function declares extra locals. -/
theorem decode_emit {n : Nat} {bs : ByteArray} (h : emit n = .ok bs) :
    Binary.Core.decode? bs = some (module n) := Bytes.Proofs.decode h

example : (emit (2 ^ 30 + 1)).toOption = none := rfl

end Silmaril.Wasm.Execution.ForthEngine.Device
