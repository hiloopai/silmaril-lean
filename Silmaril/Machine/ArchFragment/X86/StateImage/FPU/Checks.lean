module

import Silmaril.Machine.ArchFragment.X86.StateImage.FPU.Thms
meta import Silmaril.Machine.ArchFragment.X86.StateImage.FPU.Codec

open Silmaril.Machine.ArchFragment.X86.StateImage FPU

#guard [env .w16, env .w32, fsave .w16, fsave .w32, fregs, fx .selectors, fx .flat64,
  fxregs, userI387, fpstate64].map Layout.size == [14, 28, 94, 108, 112, 512, 512, 512, 512, 512]
#guard ((fx .selectors).find? "fcs").map Prod.fst == some 12
#guard ((fx .flat64).find? "fcs").isNone
#guard (fx .flat64).aligned 16 && !(fx .flat64).aligned 8 && userI387.aligned 8

-- TOP 7, physical R7 occupied, ST(0) negative zero, ignored high bits set.
private def sample : Image (fx .flat64) :=
  ⟨.ofNat _ ((7 <<< 27) + (1 <<< 39) + (1 <<< 198) + (3 <<< (32 * 8 + 79)) +
    (17 <<< (400 * 8)) + (23 <<< (511 * 8)))⟩

#guard (fxState sample).tag == 0x7fff
#guard ((fxState sample).read 7).sign
#guard xmm sample 15 == 17
#guard (mxcsr? sample 0xffbf).isNone && mxcsr? sample 0xffff == some 64
#guard decode? (fx .flat64) sample.encode == some sample
#guard (savedState .w16 ⟨.ofNat _ (0x55AA <<< 32)⟩).tag == 0x55AA
#guard (savedState .w32 ⟨.ofNat _ (0x55AA <<< 64)⟩).tag == 0x55AA

/--
info: 'Silmaril.Machine.ArchFragment.X86.StateImage.FPU.logical_physical' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms logical_physical

/--
info: 'Silmaril.Machine.ArchFragment.X86.StateImage.FPU.physical_logical' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms physical_logical

/--
info: 'Silmaril.Machine.ArchFragment.X86.StateImage.FPU.saved_read' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms saved_read

/--
info: 'Silmaril.Machine.ArchFragment.X86.StateImage.FPU.fx_read' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fx_read

/--
info: 'Silmaril.Machine.ArchFragment.X86.StateImage.FPU.occupancy_collision' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms occupancy_collision
