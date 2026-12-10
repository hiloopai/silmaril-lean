module

import Silmaril.Machine.ArchFragment.X86.StateImage.Linux.Thms
meta import Silmaril.Machine.ArchFragment.X86.StateImage.Linux.Codec

open Silmaril.Machine.ArchFragment.X86.StateImage Linux

#guard [ptRegs, userRegs, sigcontext, ucontext, rtSigframe, prstatus, user].map Layout.size ==
  [168, 216, 256, 304, 440, 336, 928]
#guard (user.find? "u_debugreg").map Prod.fst == some 848
#guard (decode? ptRegs (List.replicate 216 0)).isNone
#guard (decode? rtSigframe (List.replicate 439 0)).isNone

private def sample : List UInt8 := (List.range 440).map UInt8.ofNat

#guard ((decode? rtSigframe sample).map Image.encode) == some sample
#guard ((decode? rtSigframe sample >>= frameContext?).map
  fun x => (General.signal.core x).regs .rax) == some 0x9f9e9d9c9b9a9998
#guard (userCore? ⟨.ofNat _ (1 <<< (136 * 8 + 16))⟩).isNone
#guard ((coreRegs? ⟨.ofNat _ (42 <<< (8 * (112 + 168)))⟩ >>= userCore?).map
  UserCore.fsBase) == some 42

/--
info: 'Silmaril.Machine.ArchFragment.X86.StateImage.decode_encode' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms decode_encode

/--
info: 'Silmaril.Machine.ArchFragment.X86.StateImage.encode_decode' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms encode_decode

/--
info: 'Silmaril.Machine.ArchFragment.X86.StateImage.Linux.slot_layout' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms slot_layout

/--
info: 'Silmaril.Machine.ArchFragment.X86.StateImage.Linux.read_core' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms read_core
