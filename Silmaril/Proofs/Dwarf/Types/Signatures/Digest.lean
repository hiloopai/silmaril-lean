module

public import Silmaril.Dwarf.Types.Signatures.Digest
import Silmaril.Dwarf.Wire.Thms

public section
namespace Silmaril.Proofs.Dwarf.Types.Signatures

open Silmaril.Dwarf Silmaril.Dwarf.Types.Signatures

theorem pad_blocks (bs : List UInt8) :
    (MD5.pad bs).length % 64 = 0 ∧ bs.length + 9 ≤ (MD5.pad bs).length := by
  simp [MD5.pad, Wire.encode, Wire.Endian.order, Wire.lowBytes]
  omega

theorem digest_length (bs : List UInt8) : (MD5.digest bs).length = 16 := by
  simp [MD5.digest, Wire.encode, Wire.Endian.order, Wire.lowBytes]

theorem signature_bytes (e : Wire.Endian) (bs : List UInt8) :
    MD5.signature e bs < 2 ^ 64 ∧
      Wire.encode e 8 (MD5.signature e bs) = (MD5.digest bs).drop 8 := by
  have h := Wire.encode_decode e ((MD5.digest bs).drop 8)
  simpa [MD5.signature, digest_length] using h

end Silmaril.Proofs.Dwarf.Types.Signatures
