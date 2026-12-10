module

import Silmaril.X86.Intrinsics.AES.Thms
meta import Silmaril.X86.Intrinsics.AES.Defs

open Silmaril.X86.Intrinsics.AES

-- FIPS 197 (2001), Appendix C.1. Register literals print byte 15 first.
private def start : Block := 0xf0e0d0c0b0a090807060504030201000
private def key1 : Block := 0xfe76abd6f178a6dafa72afd2fd74aad6
private def after1 : Block := 0xe48f12cbd843182d68ce5a85e810d889
private def key9 : Block := 0x4e972cbe9ced9310685785f0d1329954
private def after9 : Block := 0x89b6108b6e21610b9e77b5f23d7c6ebd
private def key10 : Block := 0xc5302b4d8ba707f3174a94e37f1d1113
private def cipher : Block := 0x5ac5b47080b7cdd830047b6ad8e0c469

#guard aesenc start key1 == after1
#guard aesenclast after9 key10 == cipher
#guard aesdeclast (cipher ^^^ key10) 0 == after9
#guard aesdec (cipher ^^^ key10) (aesimc key9) == 0x2f7011a10ef4bb96b59aa06ba190d954
-- FIPS 197 §5.3.5. The untransformed key goes before inverse mixing.
#guard aesimc (aesdeclast (cipher ^^^ key10) key9) == 0x2f7011a10ef4bb96b59aa06ba190d954
#guard aeskeygenassist 0x0f0e0d0c0b0a09080706050403020100 1 ==
  0xfe76abd676abd7fef2c56f6ac56f6bf2

private theorem blocks : Silmaril.X86.Datatype.Packed 512 128 := ⟨by decide, by decide⟩
private def result := wide blocks false false (blocks.put 0 3 start) (blocks.put 0 3 key1)

#guard blocks.get result 3 == after1
#guard blocks.get result 2 == 0x63636363636363636363636363636363
