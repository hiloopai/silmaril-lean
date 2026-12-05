module

public import Silmaril.Elf.Link.Storeld.SysLoader.Defs
public import Silmaril.Process.CLI.Sha256

/-! Optional binding of the abstract probe digest to SHA-256. -/

@[expose] public section
set_option autoImplicit false

namespace Silmaril.Elf.Link.Storeld.SysLoader

/-- Pack SHA-256 bytes in STORELD1 wire order. The first digest byte is the
least-significant byte of the Phase 1 `BitVec 256`. -/
def sha256 : DigestFn := fun bytes =>
  let hash := Silmaril.Crypto.SHA256.digest (bytes.map UInt8.ofBitVec)
  BitVec.ofNat 256 (Silmaril.X86.Link.Blob.valueLE (hash.map UInt8.toBitVec))

end Silmaril.Elf.Link.Storeld.SysLoader
