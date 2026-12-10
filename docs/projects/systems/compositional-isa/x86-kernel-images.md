# Task-local storage on Linux x86-64

[Kernel](../../../../Silmaril/Machine/ArchFragment/X86/StateImage/Kernel)
extends the [register-image guide](x86-state-images.md). The source is Linux
v6.12, `adc218676eef25575469234709c2d87185ca223a`. These are selected
kernel C objects associated with native userspace register storage. Only
`user_desc` here is a UAPI structure. No pointer is followed. No projection
determines which cached values are live.

## Premises

Little-endian GNU C x86-64 LP64, standard GCC bitfield allocation, no
structure randomization, `CONFIG_X86_64`, no `CONFIG_VM86`. `Shadow` selects
`CONFIG_X86_USER_SHADOW_STACK`. Assume 4096-byte PAGE_SIZE, four-byte
refcount_t, [three TLS entries][segment], [four breakpoint pointers and
65536 I/O bitmap bits][processor]. C alignment and captured byte count are
separate. A kernel with different definitions, compilation settings or
instrumentation needs separate evidence.

## Register storage

| Declaration | Bytes and offsets | Scope |
| --- | --- | --- |
| [inactive_task_frame, fork_frame][switch] | 56, 224 | Inactive **kernel** callee saves and return address. Fork appends pt_regs at 56. Neither is a complete userspace state alone. |
| [fred_frame][fred] | 184 | Entry pt_regs followed by 16-byte fred_info, event data and reserved word. CSX and SSX retain FRED extension bits. No event-type interpretation. |
| [thread_struct][processor] | Static 4416, alignment 64 | TLS slots 0–23, kernel SP at 24, selectors 32–39, bases 40/48, four pointers 56–87, virtual DR6 and ptrace DR7 at 88/96, fault metadata 104–127. |
| [thread_shstk][shstk] | 16 | When configured, features and locked mask at 152/160, base and size at 168/176. Allocation metadata, distinct from the saved user SSP. |
| [io_bitmap][io] | 8208 | Separate referenced object. Sequence, refcount, maximum active byte count and full bitmap. `bitmap?` rejects counts above 8192. |
| [desc_struct][desc], [user_desc][ldt] | 8 packed, 16 | Raw TLS descriptor and distinct LDT request. No conversion between the two. |

The thread I/O bitmap pointer is at 128, IOPL emulation at 136,
iopl_warn at bit 0 of byte 144 and PKRU at 148. PKRU is a scheduled-out
cache. Unnamed bits in bitfield units remain uninterpreted. With shadow
stacks disabled, 152–191 is alignment padding. With them enabled,
184–191 is padding. Both variants place `fpu` at 192.
`thread_size` proves length alone cannot identify the configuration.

`tls?` reads one GDT slot. `pack_read` and `read_pack` prove that BASE32,
LIMIT20, the access byte (type, S, DPL, P) and flags nibble (AVL, L, D, G)
partition the descriptor exactly. The limit is unscaled. This says nothing
about hidden FS/GS bases or which selector is loaded. The native user_desc
flags occupy bits 0–7 of the last word, including lm at bit 7. Compat lacks
that bit. Unused high bits survive the raw codec.

## FPU wrappers

The [FPU declarations][types] include the following.

* `fpu_state_config` with global sizes and feature masks, 40 bytes.
  `fpu_state_perm` with permission mask and two sizes, 16 bytes.
* `fpu` has a 64-byte prefix with last CPU, timestamp, active and inactive
  pointers, task and guest permissions. Its embedded `__fpstate` starts at 64.
  The active pointer may refer elsewhere. `embedded?` always reads the
  embedded object, without consulting either pointer.
* `fpstate` has a 64-byte prefix with kernel size, user size, two feature masks,
  XFD and four bits at byte 32 (is_valloc, is_guest, is_confidential, in_use).
  The union `fpregs_state` has static size 4096 through its padding member.
  Its alternatives are legacy, FX, software emulation and flexible XSAVE.
  The static sizes of fpstate and fpu are 4160 and 4224.
* At runtime, supply the captured byte extent of the union starting at
  thread offset 320. This parameter models an available storage span, even
  when it differs from the static C size. `payload?` checks the declared
  kernel size against both the selected layout and captured span. It does
  not authenticate the format, establish active ownership, compare feature
  masks, or infer that an embedded buffer has the capacity of a separately
  allocated one. User size describes a different representation.

No layout for the full task_struct, perf_event pointees, VM86, KVM guests,
software FPU emulation, TSS, general descriptor tables or per-CPU state is
asserted. Page table wrappers belong to the paging lane.

## Verification

```sh
lake build --wfail +Silmaril.Machine.ArchFragment.X86.StateImage.Kernel.Checks
git ls-files 'Silmaril/Machine/ArchFragment/X86/StateImage/Kernel/*.lean' \
  'Silmaril/Proofs/Machine/ArchFragment/X86/StateImage/Kernel/*.lean' |
  sed 's|/|.|g;s/\.lean$//' | lake env xargs -n 1 leanchecker --verbose
python3 tests/state-image/kernel-layout.py
```

The [harness](../../../../tests/state-image/kernel-layout.py) accepts an
optional source tree, checks pinned header hashes and compiles selected
declarations with explicit typedefs and macros. It compares Lean field
widths, offsets, static sizes and alignments, then executes representative
bitfield fixtures in both configurations. Tested with GCC 14.2.0 on
x86-64. These checks do not validate every bitfield or a running kernel.

[segment]: https://github.com/torvalds/linux/blob/adc218676eef25575469234709c2d87185ca223a/arch/x86/include/asm/segment.h
[processor]: https://github.com/torvalds/linux/blob/adc218676eef25575469234709c2d87185ca223a/arch/x86/include/asm/processor.h
[switch]: https://github.com/torvalds/linux/blob/adc218676eef25575469234709c2d87185ca223a/arch/x86/include/asm/switch_to.h
[fred]: https://github.com/torvalds/linux/blob/adc218676eef25575469234709c2d87185ca223a/arch/x86/include/asm/fred.h
[shstk]: https://github.com/torvalds/linux/blob/adc218676eef25575469234709c2d87185ca223a/arch/x86/include/asm/shstk.h
[io]: https://github.com/torvalds/linux/blob/adc218676eef25575469234709c2d87185ca223a/arch/x86/include/asm/io_bitmap.h
[desc]: https://github.com/torvalds/linux/blob/adc218676eef25575469234709c2d87185ca223a/arch/x86/include/asm/desc_defs.h
[ldt]: https://github.com/torvalds/linux/blob/adc218676eef25575469234709c2d87185ca223a/arch/x86/include/uapi/asm/ldt.h
[types]: https://github.com/torvalds/linux/blob/adc218676eef25575469234709c2d87185ca223a/arch/x86/include/asm/fpu/types.h
