module

public import Silmaril.Wasm.Execution.ForthEngine.Device.Defs
public import Silmaril.Wasm.Binaryen.Exe.Encode

/-! # Checked binary emission of the cell dictionary -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Device

/-- Reject capacities above memory32 before narrowing any operand. -/
def emit (n : Nat) : Except String ByteArray :=
  if n ≤ 2 ^ 30 then
    (fun bs => ⟨bs.toArray⟩) <$> Binaryen.Exe.encodeModule? (module n)
  else .error "device capacity exceeds 2^30 cells"

end Silmaril.Wasm.Execution.ForthEngine.Device
