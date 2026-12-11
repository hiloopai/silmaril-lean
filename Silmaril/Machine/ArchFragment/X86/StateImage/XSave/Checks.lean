module

import Silmaril.Machine.ArchFragment.X86.StateImage.XSave.Thms
meta import Silmaril.Machine.ArchFragment.X86.StateImage.XSave.Linux

open Silmaril.Machine.ArchFragment.X86.StateImage XSave
open Silmaril.KBytes (unpack)

-- Synthetic standard offsets. The metadata arrives out of order.
private def vector : Profile := {
  form := .standard, storage := 0xe7
  metadata := [⟨7, 1024, 1664, false, false⟩, ⟨6, 512, 1152, false, false⟩,
               ⟨2, 256, 576, false, false⟩, ⟨5, 64, 1088, false, false⟩] }

private def atByte (off v : Nat) := v <<< (8 * off)

private def vectorBytes (present : Nat) := unpack 2688
  (atByte 160 1 + atByte 464 0xe7 + atByte 512 present + atByte 576 2 +
   atByte 855 33 + atByte 1144 42 + atByte 1152 3 + atByte 2624 4)

#guard vector.layout?.map Layout.size == some 2688
#guard ((regset? vector (vectorBytes 0xe6) >>= fun s => s.zmm? 0).map BitVec.toNat) ==
  some (1 + atByte 16 2 + atByte 32 3)
#guard (regset? vector (vectorBytes 0x80) >>= fun s => s.zmm? 31) == some 4
#guard (regset? vector (vectorBytes 0x20) >>= fun s => s.opmask? 7) == some 42
#guard (regset? vector (vectorBytes 0xe2) >>= fun s => s.zmm? 0).isNone
#guard (regset? vector (vectorBytes 0x100)).isNone
#guard (regset? vector (vectorBytes 0)).map (fun s => s.raw.encode) == some (vectorBytes 0)
#guard (inspect? vector (unpack 2688 (atByte 575 1))).isNone
#guard (layout? .standard 7 []).isNone
#guard (layout? .standard 7 (vector.metadata ++ vector.metadata)).isNone
#guard (layout? .standard 7 [⟨2, 256, 575, false, false⟩]).isNone
#guard (layout? .standard 0x27 [⟨2, 256, 576, false, false⟩,
  ⟨5, 64, 800, false, false⟩]).isNone

private def compact : Profile := {
  form := .compactSupervisor, storage := 0x60a03,
  metadata := [⟨9, 8, 2688, false, false⟩, ⟨11, 16, 0, false, true⟩,
               ⟨17, 64, 2752, true, false⟩, ⟨18, 8192, 2816, true, false⟩] }

private def compactBytes := unpack 8896
  (atByte 512 0x40a00 + atByte 520 0x8000000000060a03 + atByte 576 0x12345678 +
   atByte 592 0xabcd + atByte 639 0xff + atByte 8895 0x5a)

#guard compact.layout?.map Layout.size == some 8896
#guard (layout? .compactUser compact.storage compact.metadata).isNone
#guard (inspect? compact (unpack 8896 (atByte 520 0x8000000000040a03))).isNone
#guard (inspect? compact compactBytes >>= Snapshot.pkru?) == some 0x12345678
#guard (inspect? compact compactBytes >>= Snapshot.cetUser? >>= fun x => x.read? "user_ssp" 8)
  == some 0xabcd
#guard (inspect? compact compactBytes >>= fun s => s.tile? 8 7 >>= fun x => x.window? 1023 1)
  == some 0x5a
#guard (inspect? compact compactBytes >>= Snapshot.tileConfig?).isNone

private def note := unpack 16 (2 + atByte 4 256 + atByte 8 576)
private def avx : Profile := ⟨.standard, 7, [⟨2, 256, 576, false, false⟩], .flat64⟩

#guard (noteProfile? 7 note >>= Profile.layout?) == avx.layout?
#guard (noteProfile? 7 (note.take 15)).isNone
#guard (noteProfile? 7 (note.take 15 ++ [1])).isNone

private def signalBytes (n : Nat) := unpack 836
  (atByte 464 0x46505853 + atByte 468 836 + atByte 472 7 + atByte 480 n +
    atByte 512 3 + atByte 832 0x46505845)

#guard (signal? avx (signalBytes 832)).isSome
#guard (signal? avx (signalBytes 831)).isNone
#guard (signal? avx ((signalBytes 832).take 832 ++ [0, 0, 0, 0])).isNone
#guard (regset? avx ((signalBytes 832).take 832)).isNone
#guard (signalFxsrOnly? (unpack 512
  (atByte 464 0x46505853 + atByte 468 516 + atByte 480 512))).isSome
#guard (signalFxsrOnly? ((signalBytes 832).take 512)).isNone
#guard (signalFX? (unpack 512 0)).isSome
#guard (signalFX? ((signalBytes 832).take 512)).isNone

/--
info: 'Silmaril.Machine.ArchFragment.X86.StateImage.XSave.round64_spec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms round64_spec

/--
info: 'Silmaril.Machine.ArchFragment.X86.StateImage.XSave.absent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms absent

/--
info: 'Silmaril.Machine.ArchFragment.X86.StateImage.XSave.inspect_encode' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inspect_encode

/--
info: 'Silmaril.Machine.ArchFragment.X86.StateImage.XSave.encode_inspect' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms encode_inspect

/--
info: 'Silmaril.Machine.ArchFragment.X86.StateImage.spans_bounded' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms spans_bounded

/--
info: 'Silmaril.Machine.ArchFragment.X86.StateImage.spans_ordered' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms spans_ordered
