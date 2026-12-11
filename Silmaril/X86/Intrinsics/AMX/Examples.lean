module

import Silmaril.X86.Intrinsics.AMX.Thms
meta import Silmaril.X86.Intrinsics.AMX.Defs

open Silmaril.X86.Intrinsics.AMX

#guard !(Shape.valid ⟨0, 1⟩)
#guard !(Shape.valid ⟨17, 64⟩)
#guard Shape.valid ⟨16, 64⟩
#guard sttilecfg tilerelease |>.isNone

-- A valid palette-1 shape can be zeroed but cannot be transferred (AMX-E3).
private def narrow : State :=
  ⟨{ shape := fun _ => ⟨1, 3⟩ }, by decide +kernel, fun _ _ => 1⟩

#guard (tilezero narrow 0).isSome
#guard (tileloadd narrow 0 (fun _ => 0)).isNone
#guard (tilestored narrow 0).isNone
#guard !(Shape.canTransfer ⟨1, 4⟩ 1)

-- Two output rows, one dword per row, two groups of four products.
private def cfg : Config := { shape := fun n => if n = 1 then ⟨2, 8⟩ else ⟨2, 4⟩, start := 1 }
private def bank : State := ⟨cfg, by decide +kernel, fun n r =>
  if n = 1 then 0x0000000200000001 else if n = 2 then BitVec.ofNat 512 (r.val + 3) else 5⟩

#guard !(compatible {} cfg 0 1 1)
#guard !(compatible {} cfg 0 2 1)
#guard !(compatible { maxK := 1 } cfg 0 1 2)
#guard !(compatible {} { shape := fun _ => ⟨1, 5⟩ } 0 1 2)
#guard (tdpbuud {} bank 0 1 2).any fun s =>
  s.data 0 1 == 16 && s.data 0 2 == 0 && s.data 1 0 == bank.data 1 0 && s.config.start == 0
#guard (tileloadd bank 0 (fun _ => 0x123456789a)).any fun s =>
  s.data 0 0 == 5 && s.data 0 1 == 0x3456789a && s.data 0 2 == 0
#guard (tilestored bank 0).any fun (_, image) =>
  image 0 0 == none && image 1 0 == some 5 && image 1 4 == none
#guard (tilezero bank 1).any fun s => s.data 1 0 == 0 && s.data 0 0 == 5

#guard intCell .signed .signed 0 [(255, 128)] == 128
#guard intCell .signed .unsigned 0 [(255, 128)] == -128
#guard intCell .unsigned .signed 0 [(255, 128)] == -32640
#guard intCell .unsigned .unsigned 0 [(255, 128)] == 32640
#guard intCell .unsigned .unsigned 0xffffffff [(1, 1)] == 0

-- Smallest positive subnormal times one. Only FP16 survives.
#guard floatCell .bf16 0 [(1, 0x3f80)] == 0
#guard floatCell .fp16 0 [(1, 0x3c00)] == 0x33800000
-- Normal BF16 inputs, subnormal FP32 result. Destination DAZ also applies.
#guard floatCell .bf16 1 [(0x0080, 0x3f00)] == 0
-- Low chain 4096² - 4096², high chain 1. Interleaving would lose the unit.
#guard floatCell .fp16 0 [(0x3c006c00, 0x3c006c00), (0xec00, 0x6c00)] == 0x3f800000
-- Infinity times zero, and a signaling NaN (reference payload choice).
#guard floatCell .bf16 0 [(0x7f80, 0)] == 0xffc00000
#guard floatCell .bf16 0 [(0x7f81, 0x3f80)] == 0x7fc10000
