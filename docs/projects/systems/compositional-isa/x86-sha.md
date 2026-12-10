# SHA register mathematics

`Silmaril.X86.Intrinsics.SHA` implements the seven SHA and three optional
SHA512 instructions in Intel vol. 2B pp. 4-630–638 and vol. 2C pp. 5-744–749.
The function names are the lowercase mnemonics. The register values are
finite word families with index zero at bit zero via the
[packed codec](x86-datatype.md). The caller parses each message word as a
big-endian integer, as in [FIPS 180-4](https://doi.org/10.6028/NIST.FIPS.180-4).
All additions wrap at the word width.

| Mnemonics | Operands in function argument order | Word order |
| --- | --- | --- |
| SHA1MSG1, SHA1MSG2 | two XMM dword groups | earliest word high |
| SHA1RNDS4 | ABCD, four words with E added to the first, imm8 | A high, first word high |
| SHA1NEXTE | original ABCD, next four words | add ROTL30(A) to high word, preserve other three |
| SHA256MSG1, SHA256MSG2 | two XMM dword groups | earliest word low |
| SHA256RNDS2 | CDGH, ABEF, implicit XMM0 supplied explicitly | C and A high, W+K in lanes 0 and 1 |
| VSHA512MSG1 | YMM qwords, XMM pair | earliest word low, only low qword of pair used |
| VSHA512MSG2 | two YMM qword groups | earliest word low |
| VSHA512RNDS2 | CDGH and ABEF in YMM values, W+K in XMM pair | C and A high, first W+K low |

## What the projections prove

For a sixteen-word window, `schedule1` XORs words 8–11 into MSG1's
output before MSG2. MSG2 reuses word 16 to compute word 19.
`schedule256` and `schedule512` add aligned words 9–12 between MSG1
and MSG2, then reuse words 16 and 17 for 18 and 19. The schedule
theorems identify the four results with successive scalar recurrence
steps on the reversed window. For the padded message `abc`, W16 is
`c2c4c700` for SHA-1, `61626380` for SHA-256 and `6162638000000000`
for SHA-512.

SHA-1 uses the low two bits of imm8 to choose the function and constant
for rounds 0–19, 20–39, 40–59 or 60–79. `sha1_projection_at` covers
any four rounds inside the selected group. `nexte_projection` supplies
the missing E for chaining. After two SHA-2 rounds the result contains
new ABEF and the original ABEF is new CDGH. `join_split` reconstructs
the entire state from those projections. The examples check all four
SHA-1 selectors, ignored bits, both word orders and the first rounds of
`abc` at all three widths.

The reference steps reuse [SHA-1](../../../../Silmaril/Crypto/SHA1/Defs.lean)
and [SHA-256](../../../../Silmaril/Crypto/SHA256.lean). For SHA-512 the
local scalar step and recurrence follow FIPS §§4.1.3 and 6.4.2.
There is no new digest implementation, security claim, decoder, memory
interface or hardware dispatch. SM3 (VSM3MSG1, VSM3MSG2, VSM3RNDS2)
and SM4 (VSM4KEY4, VSM4RNDS4) implement distinct algorithms and are
outside this API.

## Reference and checks

[Intel SDM 325462-090US, February 2026, vol. 2](https://cdrdv2-public.intel.com/874240/325462-090-sdm-vol-1-2abcd-3abcd-4.pdf)
(SHA-256 `3686e42931e893b5016c70fb131403795ef173237d073afcfec52755fcd3ea50`).

[Definitions](../../../../Silmaril/X86/Intrinsics/SHA/Defs.lean) ·
[Theorems](../../../../Silmaril/X86/Intrinsics/SHA/Thms.lean) ·
[Executable checks](../../../../Silmaril/X86/Intrinsics/SHA/Examples.lean)

```sh
lake build --wfail +Silmaril.X86.Intrinsics.SHA.Examples
lake env leanchecker Silmaril.X86.Intrinsics.SHA
lake env leanchecker Silmaril.Proofs.X86.Intrinsics.SHA
```
