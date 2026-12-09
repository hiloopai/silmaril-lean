module

public import Silmaril.Elf.Link.Storeld.Example.ABI.Defs

@[expose] public section

set_option autoImplicit false

namespace Silmaril.Elf.Link.Storeld.Example

open Silmaril.X86
open Silmaril.X86.Link (Blob)


def leafFile : Blob := fixtureBlob 1030 [
  -- ELF header and program headers
  (0x0, 0x40_0000000000000000_00000001003e0003_0000000000000000_00010102464c457f),
  (0x28, 0x500000001_0000000000000002_0038004000000000_0000000000000000),
  (0x50, 0x1000_0000000000000406_0000000000000406_0000000000000000_0000000000000000),
  (0x78, 0x95_0000000000000200_0000000000000200_0000000000000200_000000046574534c),
  (0xa0, 0x8_0000000000000095),
  -- STORELD1 metadata
  (0x200, 0x1_31444c45524f5453),
  (0x228, 0x78696e2f0000008e_000002000000004c_0000004400000001_0000004400000000_0000004400000000),
  (0x250, 0x2d30303030303030_3030303030303030_3030303030303030_3030303030303030_302f65726f74732f),
  (0x278, 0x746c7573_6572006661656c2d_646c65726f74732d_6c6972616d6c6973),
  -- Executable code
  (0x400, 0xc300000007b8)]

/-- SHA-256 a9b54d5aeabee347822892d5a23c05cde2af26ae71024550dac059824c53b855, in wire byte order. -/
def leafDigest : Digest := 0x55b8534c8259c0da_50450271ae26afe2_cd053ca2d5922882_47e3beea5a4db5a9


def leafImage : Image := (parse leafFile).get (by decide +kernel)

def leafComponent : Component leafImage leafBase :=
  ⟨trivialLibrary leafImage leafBase, fun _ _ => Iff.rfl,
    fun _ => leafContract, fun _ _ => leafContract⟩

end Silmaril.Elf.Link.Storeld.Example
