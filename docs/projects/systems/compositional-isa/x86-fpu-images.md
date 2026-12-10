# Saved x87 and SSE state

[FPU](../../../../Silmaril/Machine/ArchFragment/X86/StateImage/FPU)
extends the [native register-image guide](x86-state-images.md). All sizes,
offsets and alignments below are in bytes. The [Intel SDM][sdm], Vol. 1,
253665-093US, figures 8-9 and 8-11, §10.5.1 and table 10-2 describe the
hardware layouts. PDF SHA-256
`f6ffc430dfa2dada4f791b1ecb462810e59827befe9a9c23f9160941eea642f9`.

| Format | Layout | Stored information |
| --- | --- | --- |
| FLDENV, F[N]STENV | `env .w16` 14, `env .w32` 28 | Protected-mode FCW, FSW, full tag, FIP/FDP offsets and selectors. FOP only in w32, low 11 bits. No data bank. |
| FRSTOR, F[N]SAVE | `fsave` 94 or 108 | Environment followed by eight packed ten-byte logical slots. |
| FXSAVE/FXRSTOR | `fx .selectors` 512, alignment 16 | In 64-bit mode without REX.W, 32-bit pointer offsets and selector fields. Selector contents depend on CPUID deprecation. |
| FXSAVE64/FXRSTOR64 | `fx .flat64` 512, alignment 16 | Full pointer words at 8 and 16. No saved selectors. |
| [Kernel FP types][types] | `fregs` 112, `fxregs` 512 | FSAVE ends before software status. FX kernel C alignment is 16. |
| [User area][user], [signal][sig] | `userI387`, `fpstate64` 512 | C alignment 8. NT_PRFPREG has eight-byte regset units. Signal delivery may append extended state. |

The FX low FTW byte at 4 indicates occupancy of **physical** registers.
Byte 5 is reserved. Each logical ST slot at 32 + 16i stores 80 data bits
and six reserved bytes (`fxSlot`). XMM0–15 start at 160. The hardware
layout reserves 416–463 and leaves 464–511 for software. A C declaration
may group these differently, e.g. `user_i387_struct.padding`. Slot contents
may be stale or unspecified. No zeroing or writing is inferred. SSE
interpretation assumes the producer actually saved SSE, including OSFXSR as
applicable. `mxcsr?` tests the register against an externally supplied allowed
mask. It does not trust MXCSR_MASK at 28. XMM and MXCSR are raw BitVecs
compatible with the existing register widths, without importing the scalar
execution state or fixing its DAZ profile.

## What survives

`savedState` and `fxState` use the existing
[x87 physical bank](x87-state.md) and `X87Extended80.ofBits`. With TOP from
FSW bits 13–11, data at ST(i) belongs to R((TOP+i) mod 8). Both permutations
are inverses. `saved_read` and `fx_read` apply to arbitrary bits, including
empty and unsupported encodings. FSAVE retains all stored tags. FX uses the
[Linux twd_fxsr_to_i387 convention][regset] to infer zero, valid or special
for occupied slots. `occupancy_collision` exhibits two different full tags
with identical occupancy. Even a plausible reconstruction cannot recover
arbitrary inconsistent tags.

FIP, FDP and FOP remain accessible in the image but are absent from
`X87State.State`. Real/v8086 layouts, MMX interpretation, IA32 signal
prefixes, exceptions, reset side effects and CPU save/restore behavior are
excluded. The round trips concern every raw byte, including ignored data.
For Linux flat64 data, reinterpret explicitly with
`decode? (FPU.fx .flat64) image.encode` after establishing the producer.

The [reproduction commands](x86-state-images.md#reproduce) include the four
C objects, TOP wraparound, negative zero, XMM15, a rejected MXCSR bit, a
nonzero high ST slot bit, software tail and both operand sizes.

[sdm]: https://cdrdv2.intel.com/v1/dl/getContent/671436
[types]: https://github.com/torvalds/linux/blob/adc218676eef25575469234709c2d87185ca223a/arch/x86/include/asm/fpu/types.h
[user]: https://github.com/torvalds/linux/blob/adc218676eef25575469234709c2d87185ca223a/arch/x86/include/asm/user_64.h
[sig]: https://github.com/torvalds/linux/blob/adc218676eef25575469234709c2d87185ca223a/arch/x86/include/uapi/asm/sigcontext.h
[regset]: https://github.com/torvalds/linux/blob/adc218676eef25575469234709c2d87185ca223a/arch/x86/kernel/fpu/regset.c#L264-L324
