module

public import Silmaril.Wasm.Execution.Core.Runtime
public import Silmaril.Wasm.Execution.ForthEngine.Device.Spec

/-! # Private memory32 representation of a Forth data space -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Device.Memory

/-- Only the first `n` little-endian cells are observable. The remaining bytes
of the last allocated page and `s` outside the logical capacity are unconstrained. -/
structure Rep (n : Nat) (mi : Core.MemInst) (s : State) : Prop where
  valid : Device.valid n
  mem32 : mi.type.address = .i32
  size : mi.bytes.size = pages n * 65536
  load {i : Cell} (hi : i.toNat < n) :
    Execution.Memory.load mi.bytes (i.toNat * 4) 4 = some (s i)

end Silmaril.Wasm.Execution.ForthEngine.Device.Memory
