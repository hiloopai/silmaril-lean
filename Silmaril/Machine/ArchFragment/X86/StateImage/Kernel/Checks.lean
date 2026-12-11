module

import Silmaril.Machine.ArchFragment.X86.StateImage.Kernel.Thms
meta import Silmaril.Machine.ArchFragment.X86.StateImage.Kernel.Codec

open Silmaril.Machine.ArchFragment.X86.StateImage Kernel

#guard [inactive, forkFrame, fredFrame, descriptor, userDesc, ioBitmap, permission, fpuConfig,
  fpstate 4096, fpu 4096, thread .enabled 4096].map Layout.size ==
  [56, 224, 184, 8, 16, 8208, 16, 40, 4160, 4224, 4416]
#guard ((thread .enabled 4096).find? "shstk").map Prod.fst == some 168
#guard ((thread .disabled 4096).find? "shstk").isNone
#guard (pack 0x12345678 0xabcde 0xf3 9).bits.toNat == 0x129af3345678bcde

private def sample : Image (thread .enabled 512) := ⟨.ofNat _
  ((0x129af3345678bcde <<< 128) + (0xcafe <<< (208 * 8)) + (512 <<< (256 * 8)) +
   (0x37f <<< (320 * 8)))⟩

private def block : Layout := ⟨16, fields 512 ["raw"]⟩

#guard (tls? sample 2).map base == some 0x12345678
#guard (sample.nested? "fpu" (fpu 512) >>= fun x => x.read? "fpstate" 8) == some 0xcafe
#guard (embedded? sample >>= fun x => payload? x block >>= fun y => y.window? 0 2) == some 0x37f
#guard (embedded? sample >>= fun x => payload? x Linux.ptRegs).isNone
#guard (payload? (extent := 511) ⟨.ofNat _ 512⟩ block).isNone
#guard (bitmap? ⟨.ofNat _ (8193 <<< 96)⟩).isNone
#guard decode? (thread .enabled 512) sample.encode == some sample

/--
info: 'Silmaril.Machine.ArchFragment.X86.StateImage.Kernel.pack_read' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pack_read

/--
info: 'Silmaril.Machine.ArchFragment.X86.StateImage.Kernel.read_pack' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms read_pack

/--
info: 'Silmaril.Machine.ArchFragment.X86.StateImage.Kernel.thread_size' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms thread_size
