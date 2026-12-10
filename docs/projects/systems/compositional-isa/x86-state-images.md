# Saved x86-64 register images

[StateImage](../../../../Silmaril/Machine/ArchFragment/X86/StateImage) is a
standalone reader for byte records. It has no process, address translation,
entry, instruction or restore semantics. This inventory fixes **Linux v6.12**
(`adc218676eef25575469234709c2d87185ca223a`), little-endian native LP64,
`CONFIG_X86_64`, ordinary GCC C layout. Kernel names are from `arch/x86`.
Internal C objects may change independently of the UAPI. Always select a
layout from the producer and ABI, never from length alone.

## Contracts

* `Core` and `UserCore` reuse `X86.Reg`, `X86.Word` and `Machine.RegisterFile`.
  Raw RFLAGS, selectors and both bases cover more than the integer execution
  state's optional arithmetic flags and FS base. No execution adapter is supplied.
* `Layout.spans` computes byte offsets by prefix sum. `find?` returns the first
  matching name. Alignment is explicit and tested separately by `aligned`.
  A byte string carries no address. Named reserved storage, software space,
  implicit or explicit padding and unspecified data survive decoding.
* `Image l` holds exactly `8 * l.size` bits. `decode_encode` and `encode_decode`
  prove both raw round trips, including rejection of short and long lists.
  `read?` checks the name, width and bounds. `nested?` checks size only.
  Semantic interpretation is a separate operation. It generally loses data.
* `Linux.read_core` identifies every GPR projection with its named field.
  `General.core` takes the low selector words. `userCore?` additionally requires
  zero upper selector bits. Neither establishes canonical addresses, valid
  flags, populated registers, Linux acceptance or a successful return to user mode.

## Native records and boundaries

| Producer | Layout in bytes | Interpretation |
| --- | --- | --- |
| [Kernel entry][entry] | `ptRegs` 168 | CSX/SSX at 136/160 retain selector unions including FRED metadata. Callee-saved slots may be unpopulated. `orig_ax` depends on event. FRED data beyond the object is excluded. [UAPI pt_regs][uentry] spells the same slots differently, e.g. `orig_rax`, `eflags`. |
| [User area][user] | `userRegs` 216, `user` 928 | FS/GS bases at 168/176. Legacy user area includes i387 at 224 and eight debug slots at 848. PEEKUSER synthesizes values. No claim of contiguous live storage. |
| [Signal][sig], [frame][frame], [ucontext][uc] | `sigcontext` 256, `altStack` 24, `ucontext` 304, `rtSigframe` 440 | Fixed prefix with opaque 128-byte siginfo. Kernel mask is eight bytes. Mcontext starts at frame offset 48. FP pointer at context offset 184 may be null. No dereference or placement rule. |
| [ELF core][elfcore], [writer][writer] | `statusCommon` 112, `prstatus` 336 | CORE/NT_PRSTATUS (1) contains the gregset at 112 and fpvalid at 328. C alignment 8 differs from note alignment 4. Ptrace NT_PRSTATUS returns just 216 bytes. |

[Signal delivery][delivery] zeroes FS/GS slots. Their historical contents
cannot recover TLS bases. [UC_SIGCONTEXT_SS and UC_STRICT_RESTORE_SS][flags]
govern SS presence and restore policy. This guide uses the native kernel
ucontext, independent of libc's larger objects. For x32 (ILP32,
`CONFIG_X86_X32_ABI`), the 64-bit context sits in a different ucontext with
compat pointers and stack. IA32 emulation has separate contexts, frames,
FP formats and register order. Neither ABI is decoded here. The [regset
selector][ptrace] depends on task mode, including CS. A 64-bit kernel alone
does not determine a dump's ABI.

## Complete native regset list at this revision

The [table and accessors][ptrace] and [note IDs][ids] distinguish five
per-thread entries and one extra architecture note. Availability and activity
are separate from the descriptor layout.

| Type | Payload and scope |
| --- | --- |
| 1 NT_PRSTATUS | General as above |
| 2 NT_PRFPREG | 512-byte FX block, CORE. See [FPU images](x86-fpu-images.md). |
| 0x201 NT_386_IOPERM | `ioPerm` full 8192-byte deny bitmap. Activity is rounded in long units. Short transfers excluded. |
| 0x202 NT_X86_XSTATE | Dynamically sized standard user image. See [XSAVE images](x86-xsave-images.md). |
| 0x204 NT_X86_SHSTK | `shadowStack` single SSP, conditional on CONFIG_X86_USER_SHADOW_STACK and activity. |
| 0x205 NT_X86_XSAVE_LAYOUT | [Extra ELF note][xstate], outside the ptrace table. See [XSAVE images](x86-xsave-images.md). |

NT_PRXFPREG and NT_386_TLS occur in the 32-bit table. ELF PRPSINFO, SIGINFO,
AUXV and FILE describe the process, signals or mappings. Note framing,
cross-thread association and those payloads are outside the register reader.

## Coverage order and remaining work

1. Native integer, signal and core records above. Related ABI families include
   [legacy and FX storage][types], then XSAVE components and Linux software
   envelopes. Preserve unused space and distinguish layout from state presence.
2. Extend userspace interpretation with TLS descriptors (`user_desc`,
   `desc_struct`), debug-register virtualization, SS and RFLAGS policy,
   alternate stacks, shadow-stack signal tokens and compat/x32 records.
3. Treat instruction encodings, syscall/return conventions, ELF note framing,
   loader state and platform feature discovery as separate contracts.
4. See [task storage](x86-kernel-images.md) for raw TLS, kernel frames and
   two configurations of the task-local record. [thread_struct][thread] caches TLS, selectors/bases, debug/fault state,
   I/O permissions, PKRU and optional shadow-stack state. Its trailing
   `fpu` and `fpstate` involve pointers and dynamic storage. The scheduled-out
   PKRU cache need not be authoritative for the current thread. No stable
   serialization of these, `task_struct`, switch frames, FRED extensions,
   TSS, descriptors, control registers or MSRs is assumed. Page tables and
   Linux entry wrappers belong to the paging development.

## Reproduce

```sh
lake build --wfail +Silmaril.Machine.ArchFragment.X86.StateImage.Kernel.Checks
python3 tests/state-image/kernel-layout.py
m=Silmaril.Machine.ArchFragment.X86.StateImage
lake build --wfail +$m.Linux.Checks +$m.FPU.Checks +$m.XSave.Checks
git ls-files 'Silmaril/Machine/ArchFragment/X86/StateImage/*.lean' \
  'Silmaril/Proofs/Machine/ArchFragment/X86/StateImage/*.lean' |
  sed 's|/|.|g;s/\.lean$//' | lake env xargs -n 1 leanchecker --verbose
python3 tests/state-image/linux-layout.py
```

Checks pin theorem axioms and execute representative reads and rejection cases.
The [harness](../../../../tests/state-image/linux-layout.py) accepts an optional
Linux source root, verifies header SHA-256 hashes, extracts declarations and
compiles static assertions against Lean-emitted offsets, sizes and alignments.
The translation unit supplies native typedefs, gregset length, timeval and
opaque siginfo explicitly. This is a check of selected declarations under
those premises, independent of the host's kernel headers. It does not build
Linux or test signal delivery, ptrace, a CPU or file provenance.

[entry]: https://github.com/torvalds/linux/blob/adc218676eef25575469234709c2d87185ca223a/arch/x86/include/asm/ptrace.h
[uentry]: https://github.com/torvalds/linux/blob/adc218676eef25575469234709c2d87185ca223a/arch/x86/include/uapi/asm/ptrace.h
[user]: https://github.com/torvalds/linux/blob/adc218676eef25575469234709c2d87185ca223a/arch/x86/include/asm/user_64.h
[sig]: https://github.com/torvalds/linux/blob/adc218676eef25575469234709c2d87185ca223a/arch/x86/include/uapi/asm/sigcontext.h
[frame]: https://github.com/torvalds/linux/blob/adc218676eef25575469234709c2d87185ca223a/arch/x86/include/asm/sigframe.h
[uc]: https://github.com/torvalds/linux/blob/adc218676eef25575469234709c2d87185ca223a/include/uapi/asm-generic/ucontext.h
[flags]: https://github.com/torvalds/linux/blob/adc218676eef25575469234709c2d87185ca223a/arch/x86/include/uapi/asm/ucontext.h
[delivery]: https://github.com/torvalds/linux/blob/adc218676eef25575469234709c2d87185ca223a/arch/x86/kernel/signal_64.c
[elfcore]: https://github.com/torvalds/linux/blob/adc218676eef25575469234709c2d87185ca223a/include/linux/elfcore.h
[writer]: https://github.com/torvalds/linux/blob/adc218676eef25575469234709c2d87185ca223a/fs/binfmt_elf.c
[ptrace]: https://github.com/torvalds/linux/blob/adc218676eef25575469234709c2d87185ca223a/arch/x86/kernel/ptrace.c
[ids]: https://github.com/torvalds/linux/blob/adc218676eef25575469234709c2d87185ca223a/include/uapi/linux/elf.h
[xstate]: https://github.com/torvalds/linux/blob/adc218676eef25575469234709c2d87185ca223a/arch/x86/kernel/fpu/xstate.c
[types]: https://github.com/torvalds/linux/blob/adc218676eef25575469234709c2d87185ca223a/arch/x86/include/asm/fpu/types.h
[thread]: https://github.com/torvalds/linux/blob/adc218676eef25575469234709c2d87185ca223a/arch/x86/include/asm/processor.h
