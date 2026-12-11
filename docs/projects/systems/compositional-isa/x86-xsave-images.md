# XSAVE images and Linux user envelopes

[XSave](../../../../Silmaril/Machine/ArchFragment/X86/StateImage/XSave)
models complete, native 64-bit-mode byte images. The [base guide](x86-state-images.md)
gives verification commands and the Linux revision. The [FX guide](x86-fpu-images.md)
identifies the Intel SDM edition. See [Vol. 1][sdm] §§13.2–13.5 and 13.6–13.8.

## Three independent inputs

1. The producer supplies the format, pointer convention, storage mask and
   component metadata. CPUID leaf 0Dh, subleaf i ≥ 2 gives size (EAX),
   standard offset (EBX), compact alignment (ECX bit 1) and supervisor
   classification (ECX bit 0). Metadata is trusted. No CPUID is executed.
2. XCOMP_BV at 520 is zero for the strict standard profile. For compact
   profiles it equals the storage mask with bit 63 set.
3. XSTATE_BV at 512 marks present components. It must be a subset of the
   storage mask. A clear bit does not free a slot in a compact layout.
   Bytes in absent slots may be stale. Software must separately determine
   which components were requested, initialized or left untouched.

| Form | Related operations | Geometry |
| --- | --- | --- |
| standard | XSAVE, XSAVEOPT, XRSTOR | Sort allocated components by supplied offset. Reject overlap, including with the fixed prefix. |
| compactUser | XSAVEC, XRSTOR | Ascending feature numbers, user components only. |
| compactSupervisor | XSAVES, XRSTORS | Ascending numbers, user and supervisor components allowed. |

All forms start with 512 legacy bytes and a 64-byte header. Base alignment
is 64. Compact placement starts at 576, rounding up to a 64-byte boundary
only when the incoming component requires it. Each allocated ID 2–62
requires exactly one positive-size descriptor. Gaps are explicit unspecified
bytes. The extent ends at the last allocated component, or 576 without one.
Extra allocation slack and partial transfers are excluded. The storage mask
is supplied even for a standard image whose header does not describe it.

`inspect?` checks exact length, masks and all 48 reserved header bytes.
`Snapshot` retains the raw image and evidence of the layout and header
checks. `inspect_encode` and `encode_inspect` prove both checked round trips.
`spans_ordered` and `spans_bounded` cover every layout including holes.
`round64_spec` bounds compact padding to 0–63 bytes and proves alignment.
`absent` rules out reading an absent extended component through `component?`.
An invalid header still has a lossless raw view through `decode?`.

## Register interpretation

The [Linux component declarations][types] and [mask definitions][masks]
give these profiles. Feature IDs have architectural meaning only given
correct metadata and mode. Sizes below are reader requirements in bytes.

| ID | Interpretation |
| --- | --- |
| 0, 1 | x87 and XMM0–15 in noncontiguous legacy fields. The FX reader handles pointers and abridged tags. MXCSR uses an external allowed mask and a conservative SSE or standard YMM presence check. |
| 2 | 256, upper 128 bits of YMM0–15 |
| 3, 4 | MPX bounds and control, 64 each. Raw only. |
| 5, 6, 7 | 64 for k0–7, 512 for upper 256 bits of ZMM0–15, 1024 for ZMM16–31 |
| 9 | 8, low 32 bits PKRU, remaining bytes retained |
| 11 | 16, user CET controls and SSP, **supervisor** component. Linux user regsets expose SSP separately. |
| 17, 18 | 64 raw TILECFG bytes and a supplied count of 1024-byte tile slots. No palette, permission, XFD or matrix interpretation. |
| Other | Opaque if supplied. Includes supervisor PASID, LBR, kernel CET and extensions outside the pinned user mask. |

Vector views use the same Fin 32, Fin 8 and BitVec widths as
[Features.State](../../../../Silmaril/X86/Features/State.lean). This keeps
the reader independent of vector instruction semantics and numeric lane
interpretation. ZMM0–15 require all three present pieces, ZMM16–31 only
component 7. No zero extension or initial-state synthesis. Geometry checks
do not establish legal XCR0/XSS bundles, producer support, dependency
closure, privileges, instruction outcomes or the safety of a restore.

## Linux v6.12

* [Kernel xregs_state][types] has a flexible tail. [user_xstateregs][user]
  and [signal _xstate][sig] declarations reach YMMH at 576 and end at 832.
  Their C sizes do not bound a complete dynamic record.
* [NT_X86_XSAVE_LAYOUT][layout] is a LINUX core-note descriptor containing
  packed 16-byte type/size/offset/flags records. `noteProfile?` checks
  complete ordered coverage of the supplied OS mask and zero flags.
  Missing compact-alignment information prevents use as compact metadata.
* [NT_X86_XSTATE export][export] places the OS mask at 464.
  `regset?` requires an exact match there. The [kernel header validator][validate]
  requires a user mask, zero XCOMP_BV and zero reserved bytes. This reader
  checks a complete exported descriptor, independent of ptrace setter policy.
* [Signal delivery][delivery] puts `_fpx_sw_bytes` at 464 instead.
  `signal?` checks magic1, extended_size, layout mask, xstate_size and
  magic2 at the end. The returned raw image excludes the fixed four-byte
  trailer. Supply the task's user layout, which may differ from the global
  regset layout. `signalFX?` accepts a zero marker in a 512-byte record.
  With an independently known FXSR-only producer, `signalFxsrOnly?` also
  recognizes the v6.12 epilog writing magic1 and sizes 516/512 before the
  use_xsave test, with no trailer. No fallback, pointer validation, allocation
  or sigreturn is modeled.

The tests use synthetic CPUID profiles and asymmetric register fragments,
including a misaligned compact cursor, an absent component with stored bytes,
an invalid mask, nonzero header reserve, malformed layout notes and mixed
signal/regset conventions. GCC checks selected C declarations, independently
of the synthetic geometry. No result asserts equivalence with the kernel.

[sdm]: https://cdrdv2.intel.com/v1/dl/getContent/671436
[types]: https://github.com/torvalds/linux/blob/adc218676eef25575469234709c2d87185ca223a/arch/x86/include/asm/fpu/types.h
[masks]: https://github.com/torvalds/linux/blob/adc218676eef25575469234709c2d87185ca223a/arch/x86/include/asm/fpu/xstate.h
[user]: https://github.com/torvalds/linux/blob/adc218676eef25575469234709c2d87185ca223a/arch/x86/include/asm/user.h
[sig]: https://github.com/torvalds/linux/blob/adc218676eef25575469234709c2d87185ca223a/arch/x86/include/uapi/asm/sigcontext.h
[layout]: https://github.com/torvalds/linux/blob/adc218676eef25575469234709c2d87185ca223a/arch/x86/include/uapi/asm/elf.h
[export]: https://github.com/torvalds/linux/blob/adc218676eef25575469234709c2d87185ca223a/arch/x86/kernel/fpu/xstate.c#L1083-L1195
[validate]: https://github.com/torvalds/linux/blob/adc218676eef25575469234709c2d87185ca223a/arch/x86/kernel/fpu/xstate.c#L406-L429
[delivery]: https://github.com/torvalds/linux/blob/adc218676eef25575469234709c2d87185ca223a/arch/x86/kernel/fpu/signal.c
