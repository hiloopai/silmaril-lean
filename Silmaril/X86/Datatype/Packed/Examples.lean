module

import Silmaril.X86.Datatype.Packed.Thms

open Silmaril.X86.Datatype

private theorem words : Packed 64 16 := ⟨by decide, by decide⟩
private theorem bytes : Packed 64 8 := ⟨by decide, by decide⟩
private def image := 0xFEDCBA9876543210#64

example : words.get image 3 = 0xFEDC ∧ words.put image 1 0xABCD = 0xFEDCBA98ABCD3210 :=
  by decide +kernel

example : bytes.toBytes .little image 0 = 0x10 ∧ bytes.toBytes .big image 0 = 0xFE :=
  by decide +kernel

example : bytes.ofBytes .little (fun i => UInt8.ofNat i.val) = 0x0706050403020100 ∧
    bytes.ofBytes .big (fun i => UInt8.ofNat i.val) = 0x0001020304050607 :=
  by decide +kernel

example : ¬ Packed 80 32 := fun h => (by decide : ¬ 32 ∣ 80) h.divides
