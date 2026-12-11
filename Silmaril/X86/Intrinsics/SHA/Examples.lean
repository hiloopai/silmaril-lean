module

import Silmaril.X86.Intrinsics.SHA.Thms
meta import Silmaril.X86.Intrinsics.SHA.Defs

open Silmaril.X86.Intrinsics.SHA Silmaril.Crypto

-- Padded "abc". SHA-1 consumes the high dword first.
private def first1 : Xmm := lanes 0 0 0 0x61626380
private def z : Xmm := fun _ => 0

#guard highFirst (schedule1 first1 z z (lanes 24 0 0 0)) ==
  [0xc2c4c700, 0, 0x30, 0x85898e01]
#guard highFirst (sha1rnds4 (abcd SHA1.H0) (withE first1 0xc3d2e1f0) 0xfc) ==
  [0xcdd8e11b, 0xa1390f08, 0x626414db, 0xc045bf0c]
#guard highFirst (sha1nexte (abcd SHA1.H0) (lanes 1 2 3 0)) == [0x59d148c0, 3, 2, 1]

-- Four selector groups starting at the same state with W = 1,2,3,4.
private def phaseA (sel : UInt8) : UInt32 :=
  sha1rnds4 (abcd SHA1.H0) (withE (lanes 4 3 2 1) 0xc3d2e1f0) sel 3

#guard [phaseA 0, phaseA 1, phaseA 2, phaseA 3] ==
  [0x8dedc3c1, 0x6c3f897c, 0x29c9fd16, 0x98a2c66d]

-- SHA-2 consumes the low word first. XMM0's high words are immaterial.
#guard lowFirst (schedule256 (lanes 0x61626380 0 0 0) z z (lanes 0 0 0 24)) ==
  [0x61626380, 0x000f0000, 0x7da86405, 0x600003c6]
#guard write32 (sha256rnds2 (cdgh SHA256.H0) (abef SHA256.H0)
  (lanes (0x428a2f98 + 0x61626380) 0x71374491 42 0xffffffff)) ==
  0x5a6ad9ad5d6aebcd78ce7989fa2a4622

private def initial : Working UInt64 :=
  (0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
   0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179)

#guard lowFirst (schedule512 (lanes 0x6162638000000000 0 0 0)
  (fun _ => 0) (fun _ => 0) (lanes 0 0 0 24)) ==
  [0x6162638000000000, 0x00030000000000c0, 0x0a9699a24c700003, 0x00000c0060000603]
#guard highFirst (vsha512rnds2 (cdgh initial) (abef initial)
  (readPair 0x7137449123ef65cda3ec9318d728ae22)) ==
  [0x1320f8c9fb872cc0, 0xf6afceb8bcfcddf5, 0xc3d4ebfd48650ffa, 0x58cb02347ab51f91]
