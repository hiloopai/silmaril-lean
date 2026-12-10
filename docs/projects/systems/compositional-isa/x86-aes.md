# AES register mathematics

`Silmaril.X86.Intrinsics.AES` takes register values and round keys.
There is no instruction decoding, memory, feature detection or timing model.
The [packed codec](x86-datatype.md) numbers lanes from bit zero.
Byte `4*c+r` is row `r`, column `c` in the
[FIPS 197](https://doi.org/10.6028/NIST.FIPS.197-upd1) state.

| Intel names | Operation |
| --- | --- |
| AESENC, AESENCLAST | `aesenc`, `aesenclast` |
| AESDEC, AESDECLAST | `aesdec`, `aesdeclast` |
| AESIMC, VAESIMC | `aesimc` on 128 bits |
| AESKEYGENASSIST, VAESKEYGENASSIST | `aeskeygenassist` on 128 bits and one byte |
| VAESENC, VAESENCLAST, VAESDEC, VAESDECLAST | `wide p inverse last` on 128, 256 or 512 bits |

Each wide block uses the corresponding 128-bit key block. The generic tiling
also admits mathematical widths beyond these forms. Bits outside the result
width are outside the model. `wide_frame` proves independence of other blocks.

`read_round` relates Intel's permutation-first order to the substitution-first
byte specification. The middle rounds multiply each column by the FIPS matrix
over bytes modulo 0x11b. The last rounds omit that step. AESDEC takes the
equivalent inverse cipher key (apply AESIMC to the corresponding encryption
key). AESDECLAST takes the untransformed key. The column matrices are mutual inverses and
distribute over key XOR. Thus `aesdec_imc` proves the equivalent inverse
decryption round equals AESDECLAST with the original key followed by
AESIMC. The inverse laws undo both middle and last rounds by removing
the key, undoing mixing where applicable, then applying the opposite
permutation and substitution. No full cipher inversion, key expansion
or security theorem is asserted.

The assist produces SubWord and RotWord(SubWord) XOR RCON for input words
1 and 3. RotWord moves byte 1 to byte 0. RCON affects only the low byte
of each rotated word. The frame theorem excludes dependence on words 0 and 2.
Checks use the [original FIPS 197](https://doi.org/10.6028/NIST.FIPS.197)
Appendix C.1 AES-128 trace. For example, the first keyed round maps
`00102030405060708090a0b0c0d0e0f0` to `89d810e8855ace682d1843d8cb128fe4`
in increasing byte order.

Optional Key Locker operations AESENC128KL, AESENC256KL, AESDEC128KL,
AESDEC256KL, AESENCWIDE128KL, AESENCWIDE256KL, AESDECWIDE128KL and
AESDECWIDE256KL use handles and whole ciphers and are outside this API.

## Reference and checks

[Intel SDM 325462-090US, February 2026, vol. 2](https://cdrdv2-public.intel.com/874240/325462-090-sdm-vol-1-2abcd-3abcd-4.pdf)
(SHA-256 `3686e42931e893b5016c70fb131403795ef173237d073afcfec52755fcd3ea50`).

[Definitions](../../../../Silmaril/X86/Intrinsics/AES/Defs.lean) ·
[Theorems](../../../../Silmaril/X86/Intrinsics/AES/Thms.lean) ·
[Executable checks](../../../../Silmaril/X86/Intrinsics/AES/Examples.lean)

```sh
lake build --wfail +Silmaril.X86.Intrinsics.AES.Examples
lake env leanchecker --fresh Silmaril.X86.Intrinsics.AES.Examples
```
