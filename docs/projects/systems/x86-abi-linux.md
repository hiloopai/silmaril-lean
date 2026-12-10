# Linux syscall data on x86

[Defs](../../../Silmaril/X86/ABI/Linux/Defs.lean) exports the executable API in
`Silmaril.X86.ABI.Linux`. [Thms](../../../Silmaril/X86/ABI/Linux/Thms.lean)
adds the laws. This describes the **user/kernel data boundary** of a Linux
v6.18 x86-64 kernel with IA32 emulation and x32 enabled. It specifies neither
kernel execution nor a C library calling convention.

## Using the model

1. Pick a [named signature](../../../Silmaril/X86/ABI/Linux/Catalogue.lean),
   e.g. `Native.openat`, `I386.pread64` or `X32.readv`. Each has a mode,
   untagged number, EAX selector, availability, entry symbol, source location,
   ordered C fields, continuation policy and result kind.
   `lookup m n` takes an **untagged** number. `select entry eax` takes the
   instruction family and a **wire** selector.
2. `observe entry state` takes a lossless packet of seven 64-bit register
   cells. `decode s packet` projects the operands at a known signature.
   `dispatch entry packet` also checks EAX and returns an existential
   `Call Arguments`. Its unknown alternative retains the entire packet.
   `dispatchWith` does the same with an optional input snapshot.
3. `Arguments s` is a dependent product over six slots. For example,
   `a.named "mode"` at `Native.openat` has type `BitVec 16`.
   `s.slot?` accepts runtime names. `a.integer` uses the field's signedness.
   `s.inputs` and `s.outputs` enumerate register names and low-bit widths.
4. `a.pre` and `a.post r` compute indexed syntax trees even with no
   snapshots. For payloads supply `a.pre before` or `a.post r before after`.
   Both expose `objects`. Inspect **all four** projections
   `reads`, `writes`, `mappings`, and `issues`. An empty list of ranges
   with an outstanding issue is unresolved.
5. On an existential register request use `req.ranges`, `req.reply? rax`
   and `req.replyRanges reply`. On an enriched request use `req.objects`,
   `req.replyWith? rax before after` and `req.replyObjects reply`.
   `replyWith?` uses the supplied entry snapshot and limits anew. It
   does not check that they agree with the original `dispatchWith` or
   that overlapping slices agree. Retain the same consistent entry
   snapshot and limits, or use `full.Holds` to check both trees against
   the same machine memory. Replies have the type selected by the original request. An unknown call
   retains the raw result and emits an unknown-selector obligation.

The [regressions](../../../tests/x86/abi-linux/Regression.lean) exercise both
interfaces. Here is a fixed-signature query.

```lean
open Silmaril.X86.ABI.Linux

def shortRead (raw : RawEntry) (pre post : Snapshot) : Option (Postcondition Native.read) := do
  let r ← decodeReturn Native.read 2
  return (decode Native.read raw).post r pre post
```

For a buffer at 100 and count 5 the entry write envelope is [100,105).
The successful result 2 gives [100,102). Its `Area.after` can contain exactly
two bytes. A missing byte snapshot leaves that span available. When the
**extent** depends on missing bytes, such as a path or an iovec child, the
tree records an obligation.

## Shared ABI contracts

Import [Linux.Contract](../../../Silmaril/X86/ABI/Linux/Contract.lean) for
two instances of the [indexed contract](../../../Silmaril/X86/ABI/Contract/Defs.lean).
Both use a Linux signature as the index and traversal limits as context.

* `Linux.Contract.bare` on `X86.State` checks the selector and all typed
  operands at entry and decodes the result register on return. It computes
  memory ranges with no snapshots.
* `Linux.Contract.full` on `X86.MState` additionally requires the entire
  submitted pre and post trees to equal the checked memory observations.
  The post tree uses the original arguments and entry memory for pointer
  discovery and write permission, and the final backing for output values.

For a concrete `s`, call `bare.inputs s limits args query` or
`full.outputs s limits pre post query`. Fields are `.selector`,
`.operand slot`, `.result` and `.clobber reg`. The value role includes
all occupied register slots. The address role additionally identifies
pointer and virtual base operands, and successful address results.
Unclassified integer addresses remain unresolved. For example,
`⟨.operand 1, .read, .address⟩` selects the buffer pointer of read.
`⟨.operand 1, .write, .pointee⟩` gives the buffer capacity on entry
and the logical write range on return.

The generic answer has separate register and memory completeness flags.
Pointee queries filter by originating slot and direction, retaining nested
objects and their order. Any residual in the tree makes the pointee answer
incomplete across slots because one operand can determine another's size.
A complete answer enumerates the **logical locations of the requested
field** under the rule and its observation assumptions. A positive overlap
means a modeled location intersects the probe, possibly in a conditional
envelope. A negative overlap excludes only those field locations. It gives
no bound on all kernel accesses or changes to memory. An incomplete
answer can report a positive overlap or leave the probe unresolved.
Use the Linux tree directly for payloads, issue reasons and virtual mappings.
`selector entry st` returns an optional signature. For an unknown selector
use `dispatch` to retain the raw packet.

The [contract laws](../../../Silmaril/X86/ABI/Linux/Contract/Thms.lean)
cover register observations, installation, lifting and forgetting payloads,
uniqueness at fixed states and limits, and lossless conversion of operand
ranges. The [checked examples](../../../tests/x86/abi-linux/Contract.lean)
prove an i386 readv observation and query its descriptor, nested buffer
and short return. They also exhibit `full.Holds` states with an overwritten
socket length and an uncounted datagram. These are relations on data at an
ordinary continuation.
They assert neither that the kernel took that step nor that missing payloads
are accessible.

### Opt-in byte preservation

`full.Holds` checks specific trees against the two memories at fixed
limits. `full.Step` existentially hides the trees and limits. Given a
register observation, both trees can always be formed from the memory
pair, even if some payloads are absent. The theorem `full_step_iff`
therefore identifies `full.Step s b a` with `bare.Step s b.core a.core`.
Neither requires the memories to agree outside the queried locations.

If a client can independently justify preservation, it can add
`LogicalFrame post.objects b.memory a.memory` to its premises. This
requires resolved logical write ranges and the process library's
[`Memory.WritesWithin`](../../../Silmaril/Process/Memory.lean) for their
union. That predicate freezes mapping metadata and preserves backing bytes
outside the union. It generally does not apply to operations that create,
remove or change mappings.

Use `writeOverlap post.objects probe` to test **all** logical outputs.
With the frame and a result of `some false`, `frame_byte` preserves
each backing entry in the probe and `frame_readWith` preserves checked
reads across it. A negative answer for a single slot is insufficient.
`frame_of_writeBytes` provides the assumption for a single checked store
within a known output span. The examples derive preservation for a short
read using such a store and separately prove that a valid readv step can
violate the optional frame. The library makes no claim that Linux
execution supplies this assumption.

## Register profile

| Mode | Entry and selector | Operands, in order | Result | Ordinary instruction clobbers |
|---|---|---|---|---|
| Native | SYSCALL, EAX | RDI, RSI, RDX, R10, R8, R9 | RAX | RCX, R11 |
| i386 | INT 0x80, EAX | EBX, ECX, EDX, ESI, EDI, EBP | EAX | none in this profile |
| x32 | SYSCALL, EAX with bit 30 set | RDI, RSI, RDX, R10, R8, R9 | RAX | RCX, R11 |

[Registers](../../../Silmaril/X86/ABI/Linux/Registers.lean) uses the existing
`X86.Reg`, `Word` and `State`. Clobbers describe conventional storage
locations. They impose no preservation property on special calls, the saved
context, flags, or upper bits of i386 registers. `install` writes a packet
representative to those seven cells. It does not execute the entry instruction.
The optional `mmapFlags` view uses the existing
[Linux v6.16 flag codec](../../../Silmaril/Machine/Abi/Linux/Mmap/Defs.lean),
which retains residual bits.

[Wire types](../../../Silmaril/X86/ABI/Linux/Types.lean) describe **entry
declarations** after wrapper casts. Explicit split operands keep their names
and order. For instance i386 pread64 splits the position, while x32 preadv
takes a single loff_t. The x32 common entries use 64-bit kernel longs and
ordinary pointer slots even though pointers embedded in compat user records
are four bytes. High bits in such slots survive register decoding. The
memory profile checks the 32-bit address limit. A compat_uptr_t slot itself
is 32 bits. `encode` zero-extends field bit patterns and sets unused slots to
zero. This choice also applies to negative narrow integers. Later conversions
inside a handler, ignored flags and redundant declared operands do not change
the codec. Keep `observe`'s raw packet if those discarded bits matter.

`ReturnValue s` retains a full-width word and evidence of an ordinary
continuation. `errno?` recognizes signed values from -4095 through -1.
`success?` gives the unsigned bits outside that interval, and `signed`
gives the signed view. These are conventional bit classifications.
For [F_GETOWN][getown] a successful process group ID of 42 yields -42,
indistinguishable in this observation from errno 42. For the corresponding
fcntl or fcntl64 arguments, `r.reading args` returns
`.processGroupOrErrno 42`. Other negative words in the interval are
`.errnoCandidate` and words outside it are `.value`. The effect evaluator
uses the conventional classification, so an ambiguous return can leave a
partial-error obligation. Result kinds are descriptive hints, defaulting to
kernel long. Success, validity of a descriptor, and consistency with the
request are not inferred from the machine state. Exit and exit_group have
no `ReturnValue`. Exec resumes only on error. Sigreturn restores context.
`Completion` distinguishes these transfers. Tracing, filtering, restarts,
signals, multiple clone continuations and intervening kernel state are
outside the continuation model.

## Memory and evidence

[Rules](../../../Silmaril/X86/ABI/Linux/Rules.lean) describes the operand
envelopes. [Effects](../../../Silmaril/X86/ABI/Linux/Effects.lean) interprets
them with the [memory API](../../../Silmaril/X86/ABI/Linux/Memory.lean).
Read and write are from the kernel's perspective. An in/out object appears
in both lists. Each object carries its originating slot, layout, nonempty
bounded span, optional length-indexed input and output bytes, and child
effects. Aliases and ordering are retained. Fixed records may include padding.
Many records are opaque bytes with a C type or array stride. The evaluator
decodes fields needed to follow pointers or determine lengths.

* Counts, strides, page counts, NUL terminators, nested pointer arrays,
  iovecs, msghdr and mmsghdr, socket length cells, file handles, xattr_args
  and size/version headers can determine spans. A short transfer is clamped
  to a stable capacity. A message batch uses the returned message count and the
  per-message byte counts separately. Pointer discovery uses the entry
  snapshot. Supply the same entry snapshot for post queries.
* Before return, outputs describe capacity and possible conditional stores.
  After success, transfer rules describe the logical bytes or records
  transferred. Some operations can inspect additional input or update only
  selected fields. On error the rules retain possible effects and flag
  partial effects. They provide no general bound on actual kernel accesses.
* Optional nulls and zero extents can omit objects. Required nulls,
  overflowing spans, negative signed sizes and unresolved commands have
  distinct reasons. Traversal defaults are 4,096 bytes per string, 1,024
  elements per array, and 65,536 materialized bytes per object. Limits are
  configurable. A payload can be absent even with a known extent.
* Virtual operations describe requested byte intervals. A successful mmap
  uses the returned base. Old i386 mmap additionally reads a packed six-word
  block. The model does not round mappings to huge pages, model replacement
  or backing, or classify mappings as buffer copies.
* `Snapshot.ofReader` checks lengths. Arbitrary readers must supply
  consistent slices if they are to describe one memory image.
  `Snapshot.ofMemory mem .read` uses checked process memory reads.
  `Snapshot.written before after` checks entry write permission and inspects
  the final backing bytes. An absent payload makes no assertion of
  accessibility. `Represents` on each indexed structure relates it to
  register or register-and-memory observations.

The request/reply families `registers` and `memory` fill
[`Process.TypedSyscall.Signature`](../../../Silmaril/Process/TypedSyscall/Defs.lean).
`withMemory` translates requests and projects their replies. These relations
do not require a particular kernel step or assert a frame outside the queried
locations. The existing [allocator syscall model](../../../Silmaril/X86/Sys/Defs.lean)
has its own execution assumptions.

### Conditional operands

* [i386 sched_setaffinity][mask32] rounds the CPU mask import up to a
  four-byte word. [Native and x32][mask64] import bytes. The kernel can
  first clamp the request to its configured mask size. The range is the
  caller-sized envelope including compat rounding.
* [Msgrcv][msgcopy] with MSG_COPY and IPC_NOWAIT, without MSG_EXCEPT,
  may read up to msgsz bytes from the start of msgp before receiving.
  This input is independent of the returned count. Configuration and
  the IPC namespace limit can suppress or shorten the import. Output
  includes the type word and the transferred message body.
* [Epoll control][epoll] ignores the event for DEL. ADD and MOD require
  a non-null event. [File attribute calls][fileattr] accept a
  [null path with AT_EMPTY_PATH][emptyname]. Other non-null paths still
  require a terminator.
* [Map_shadow_stack][shstk] with flag 1 places an [eight-byte restore
  token][token] at the returned base plus requested size minus eight,
  before page rounding. The native output layout stores the expected
  value, the top address with bit zero set. Query slot zero or the
  result's write/pointee location. The ordinary entry-writable snapshot
  can have no payload there because the mapping is new. The expected
  value does not attest to the actual bytes. A missing result, invalid
  token extent or compat address limit leaves the query unresolved.

### Socket lengths and partial message batches

Linux [receives the payload][recvfrom] before [reading the source address
capacity][moveaddr]. It then writes the reported address size before
copying the address. Entry and return snapshots alone can miss the
intermediate capacity. For example, the payload can replace a zero capacity
with 16. When the payload capacity overlaps the four-byte length cell,
`metadataOverlap` leaves the address unresolved and retains the larger of
the entry and reported sizes as a possible extent. If the address copy
itself could clobber the cell, the original capacity survives. The same
output-versus-cell check applies to accept, name queries, getsockopt and
the LSM size rules. [LSM module enumeration][lsm] also writes the size
before copying the list. [File handles][fhandle] copy the header last
together with the handle, after the mount ID store.

[Recvmsg][recvmsg] can reread the name length after payload and ancillary
writes. The model tests full write capacities for intersection with the
header. For batched calls it checks all counted headers, their iovec
tables, and timeout writeback. Disjoint half-open virtual address ranges
pass without an alias obligation. The model assumes no concurrent
modifications or distinct virtual addresses aliasing the same backing.
Where a metadata overlap is possible, the sampled sizes and pointers
cannot establish exhaustiveness. A traversal limit or missing metadata
also leaves an obligation.

[Recvmmsg][recvmmsg] and [sendmmsg][sendmmsg] count a message only after
storing its length. An error after transferring the next message can be
hidden by a positive return. For a returned count below the effective
limit, the post query keeps the counted prefix and a separate possible
entry at the next zero-based index. That entry uses the original header
and buffer capacities, ignoring its final length fields. The
`possibleAttempt` obligation remains even if all snapshots are available.
The call may have stopped without attempting that entry. Sendmmsg's
effective limit is capped at 1,024. The laws `recvfrom_overlap`,
`short_batch` and `Contract.unresolved_overlap` ensure that the identified
hazards prevent a definite negative pointee overlap.

The synthetic native recvfrom fixture uses the same address `0x20000`
for the four-byte payload and the length cell. The payload changes zero
to little-endian 16, and the result is 4. The IPv4 address occupies
16 bytes at `0x30000`. In the native batch fixtures the two 64-byte
headers start at `0x20f88`. The second length lies on the read-only
page at `0x21000`. A result of 1 leaves possible effects at the second
payload, `0x50000`, alongside the first at `0x40000`. The tests query
receive writes and send reads using modeled memory only.

## Coverage at v6.18

| Profile | Allocated | No vector | Stub | Scalar only | Object or virtual rules | Static residual |
|---|---:|---:|---:|---:|---:|---:|
| Native | 383 | 16 | 1 | 92 | 213 | 61 |
| i386 | 459 | 19 | 5 | 111 | 258 | 66 |
| x32 | 372 | 6 | 0 | 92 | 213 | 61 |

Each allocated entry belongs to exactly one of the last five columns.
A missing row is a hole. An allocated empty vector is `reserved`.
`sys_ni_syscall` and the remaining i386 `sys_uselib` fallback are `stub`.
Those rows have no active operands. Historical prototypes are outside this
profile. A named vector can still be unavailable in a configured kernel.
The x32 catalog includes common entries and 512–547, excluding native-only
rows. The i386 profile selects the compat override when present, including
the unavailable vm86 variants.

The regression computes the partition and prints every static residual.
These include command-specific layouts, saved frames, registered or remote
memory and other external state. Some already have computable subranges.
Unlisted calls default to a symbolic effect, including commands whose C
operands are integers. Uncovered declared pointers always emit obligations.
`Query.evaluate` accepts replacement rules. Dynamic queries can have issues
even in the object column. The table measures rule coverage. It makes no claim of
completeness of kernel semantics. Device-specific transfers, effects of
previously registered buffers and asynchronous state changes can occur
outside these operands.

The kernel checks catalog cardinalities and validates every index, mode,
arity and selector round trip. General laws cover register overlay and
observation, canonicalization, errno bounds and encoding, existential
dispatch, erasure and reply projection, first-NUL discovery, iovec bases
and total transfer length, checked memory permissions and uncovered
pointers. The extractor, C type classification, record sizes and
correspondence of the hand-authored rules with Linux are outside the proof.

## Reproduction and sources

Linux [v6.18 commit](https://github.com/torvalds/linux/commit/7d0a66e4bb9081d75c82ec4957c50034cb0ea449).
The [generator](../../../scripts/x86/linux-syscalls.py) takes the official
release archive, verifies its SHA-256 and reads it without installing
headers. It extracts names, types, numbers, arities and source coordinates
from the two tables and syscall declaration macros. It selects the default
x86-64 clone order, OLD_SIGSUSPEND3 and little-endian SC_ARG64 expansion.
It rejects unknown types, ambiguous declarations and duplicate keys.
Generated Lean data contains interface facts only. Linux source, macro bodies
and kernel implementations are not redistributed. Upstream files retain
their own licenses, including the Linux syscall note on the tables.

| Artifact | SHA-256 |
|---|---|
| [linux-6.18.tar.xz](https://cdn.kernel.org/pub/linux/kernel/v6.x/linux-6.18.tar.xz) | `9106a4605da9e31ff17659d958782b815f9591ab308d03b0ee21aad6c7dced4b` |
| [syscall_64.tbl][t64] | `ae37c49896f869681c077b14a4722b7ea3909c1906de31a2e273eacdd496102b` |
| [syscall_32.tbl][t32] | `a3dc4002329bb8624cdaeedfad27b4d337ecd0a810e5710da1ff8cdcc52cd141` |

Key references include the [register wrappers][wrap], [EAX dispatch][dispatch],
[error convention][error], [compat layouts][compat], [IA32 wrappers][ia32],
[vector transfers][rw], [socket records][socket], [compat socket records][csock],
[stat layouts][stat], [waitid and x32 rusage][wait], and
[unimplemented calls][ni]. Each prototype's `source` identifies its own
declaration in the same revision.

Use the repository's pinned Lean toolchain. Python 3.11+ and the archive are
needed only to reproduce the catalog. Omit `--check` to regenerate.

```sh
curl -fL https://cdn.kernel.org/pub/linux/kernel/v6.x/linux-6.18.tar.xz -o /tmp/linux-6.18.tar.xz
python3 scripts/x86/linux-syscalls.py /tmp/linux-6.18.tar.xz --check
lake build --wfail +Silmaril.X86.ABI.Linux.Thms +Silmaril.X86.ABI.Linux.Contract.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true tests/x86/abi-linux/Contract.lean
lake env lean -DautoImplicit=false -DwarningAsError=true --run tests/x86/abi-linux/Regression.lean
scripts/check-layout.sh
```

[t64]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/arch/x86/entry/syscalls/syscall_64.tbl
[t32]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/arch/x86/entry/syscalls/syscall_32.tbl
[wrap]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/arch/x86/include/asm/syscall_wrapper.h
[dispatch]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/arch/x86/entry/syscall_64.c
[error]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/arch/x86/include/asm/syscall.h
[compat]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/arch/x86/include/asm/compat.h
[ia32]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/arch/x86/kernel/sys_ia32.c
[rw]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/fs/read_write.c
[socket]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/include/linux/socket.h
[csock]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/include/net/compat.h
[stat]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/arch/x86/include/uapi/asm/stat.h
[wait]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/exit.c
[ni]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/sys_ni.c
[recvfrom]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/net/socket.c#L2269-L2302
[moveaddr]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/net/socket.c#L276-L307
[recvmsg]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/net/socket.c#L2824-L2876
[recvmmsg]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/net/socket.c#L2973-L3076
[sendmmsg]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/net/socket.c#L2728-L2794
[lsm]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/security/lsm_syscalls.c#L96-L119
[fhandle]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/fs/fhandle.c#L43-L111
[getown]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/fs/fcntl.c#L501-L510
[mask32]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/compat.c#L110-L217
[mask64]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/sched/syscalls.c#L1254-L1287
[msgcopy]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/ipc/msg.c#L1040-L1119
[epoll]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/fs/eventpoll.c#L2396-L2404
[fileattr]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/fs/file_attr.c#L374-L470
[emptyname]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/include/linux/fs.h#L2927-L2936
[shstk]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/arch/x86/kernel/shstk.c#L545-L571
[token]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/arch/x86/kernel/shstk.c#L50-L125
