module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.Atomic.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Target.Atomics.Defs

public section

/-! # Atomic operations: agreement with the threads opcode table

`AtomicExists` is stated from the widths alone. It holds exactly for the operations in
`Target.Atomics.table`, the encoder's table transcribed from upstream `atomics.ml`. So
the validator and the encoder agree on which atomic operations exist, but neither is
defined from the other.
-/

namespace Silmaril.Wasm.Wax.Full.Validate

open Target

theorem atomicExists_iff_opcode (op : AtomicOp) :
    AtomicExists op ↔ (Atomics.opcode? op).isSome := by
  rcases op with _ | t | ⟨t, w⟩ | ⟨t, w⟩ | ⟨r, t, w⟩ <;>
    (try cases r) <;> (try cases t) <;> (try rcases w with _ | _ | _ | _) <;> decide

/-- The required alignment of an existing operation is 1, 2, 4 or 8 bytes. -/
theorem atomicAccessBytes_mem {op : AtomicOp} (h : AtomicExists op) :
    atomicAccessBytes op ∈ [1, 2, 4, 8] := by
  rcases op with _ | t | ⟨t, w⟩ | ⟨t, w⟩ | ⟨r, t, w⟩ <;>
    (try cases t) <;> (try rcases w with _ | _ | _ | _) <;> simp_all [atomicAccessBytes,
      accessWidth, intBytes, narrowBytes]

end Silmaril.Wasm.Wax.Full.Validate
