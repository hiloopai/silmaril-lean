# Extended BPF execution

A pure, sequential interpreter and small-step relation over
[`ISA.Extended.Insn H K`](../../../Silmaril/Machine/BPF/ISA/Defs.lean).
The runtime uses Lean's core bit vectors and the ISA header. It has no
host calls. Import [`Extended.Defs`](../../../Silmaril/Machine/BPF/Extended/Defs.lean)
for execution or [`Extended.Thms`](../../../Silmaril/Machine/BPF/Extended/Thms.lean)
for proofs under `Silmaril.Machine.BPF.Extended`.

## Running a program

* `initial world ctx` sets PC to zero, R1 to the context address and R10 to
  the first frame pointer. Other registers and stack bytes start unreadable.
  `World σ` holds byte memory, a packet and arbitrary shared metadata.
* `run cfg program driver fuel state` steps a list of ISA instructions.
  `Run cfg program env fuel state result` relates the same inputs to **all**
  permitted results. `dispatch`, `step` and `Step` expose single transitions.
  `noCalls` rejects external calls. `Config` defaults to little-endian,
  permits unaligned ordinary accesses and has no relocation bindings.
* `runBytes cfg profile features bytes driver fuel state` and `RunBytes` use
  [the ISA codec](ISA.md) in the configured host byte order. Rejection
  precedes the fuel check and covers the entire stream, even unreachable
  instructions. Both wire profiles use the same execution rules. The RFC
  profile requires a zero kfunc module index. The Linux profile also
  accepts nonnegative indices. An empty stream decodes to an empty program.
* `RunResult.stop (.exit value) s` observes all 64 bits of R0.
  `.stop (.fault (.ub reason)) s` records a dynamic fault such as an invalid
  fetch, unreadable register or memory access, or call-depth overflow.
  `.stop (.fault (.rejected reason)) s` records a format, operand, relocation
  or platform rejection. Faults retain the pre-state. These tags identify
  failures in this model. They do not predict a Linux verifier verdict.
* `.exhausted s` suspends before fetching. It is neither an exit nor proof of
  divergence. Each instruction costs one step, including a wide instruction
  or external call. After suspension, advance the driver by the steps used.
  PC counts 64-bit slots. A jump can leave PC at an invalid slot on the last
  step. Its fault is observed on the next fetch.

## Instruction coverage

The semantic cases cover the initial groups in [RFC 9669 §2.4][groups].
Encoding, reserved fields and wire profiles belong to the ISA codec.
The AST interpreter checks operands as used. It does not validate unreachable
code, pointer types, subprogram boundaries, capabilities or termination.

| RFC sections | Execution |
| --- | --- |
| [§§4.1–4.2][alu], base32/64 and divmul32/64 | Wrapping arithmetic, signed and unsigned division and remainder, masked shifts, bitwise operations, NEG, MOV, MOVSX and all nine byte-order conversions. ALU32 zero-extends its result. END uses its own width. Signed remainder uses division truncated toward zero. |
| [§4.3][jumps], base32/64 | All eleven comparisons at both widths, short and long JA, static helper, BTF call, local call and EXIT. Relative targets count slots from PC + 1. Fetch rejects negative, out-of-range and wide continuation positions as UB. |
| [§§5.1–5.3][memory], base32/64 and atomic32/64 | B/H/W/DW load and store, B/H/W signed load, W/DW atomic ADD, OR, AND, XOR with optional fetch, XCHG and CMPXCHG. CMPXCHG compares at operand width and returns the old value in R0 on success and failure. |
| [§5.4][wide], base64 | All seven wide subtypes. Map FD and index resolve to handles. Contiguous map values use a second lookup and signed displacement. Variable lookup uses its ID and code lookup uses PC + 1 + signed displacement. A wide instruction advances two slots. |
| [§5.5][packet], packet | Deprecated ABS and IND for B/H/W. The concrete packet convention below supplies details left open by the RFC. |

## Platform choices and limits

**Memory and frames.** `Memory` distinguishes unmapped, uninitialized,
read-only and writable bytes. `Memory.readByte?` projects to the reader type
of [`Machine.Memory.ofReader`](../../../Silmaril/Machine/Memory/Defs.lean).
Effective address addition wraps at 64 bits. The accessed span must fit
without wrapping. All bytes must be readable for loads and writable for
stores. Atomics require both permissions and natural alignment. Each RMW
is one transition, with operands from the pre-state. There is no concurrent
memory model or scheduler for interference between instructions.

The [ABI][abi] gives R0 the result, R1–R5 the arguments, R6–R9 callee-saved
values and R10 a read-only frame pointer. A local call copies R1–R5 into
a fresh frame. Return restores R6–R10, invalidates R1–R5 and unmaps the
callee's stack. Writes to live caller memory survive return.
`initial` reserves [2³², 2³² + 4096) for eight 512-byte slots, shadowing
any supplied bytes there. R10 points one byte past the active slot.
[Frame size][stack] and [depth][depth] follow Linux constants. Slot placement,
unreadable scratch registers and full per-frame allocation are modeling
choices. There is no aggregate stack-budget check, allocation provenance,
or isolation between adjacent mapped spans.

**External effects.** `Request H K σ` separates helper and kfunc targets
with `Sum H K` and supplies five optional arguments and the current world.
A returned reply supplies R0 and replaces the whole world, invalidating
R1–R5 while preserving R6–R10 and caller-frame metadata. Caller stack
bytes may change in the replacement world. Other replies terminate the
invocation with a value and world, or report a fault. An environment
is an arbitrary predicate on requests and replies. It must impose any
required argument, frame-memory, map and resource invariants. An empty
reply set has no transition. Explicit failure requires a permitted failure
reply. A driver selects a reply using the step number and request.
`Follows` checks the choices on the path actually taken.

**Linux v6.18.** The [UAPI][uapi] distinguishes static IDs from BTF kfunc IDs
and supports a module index. The VM passes identifiers to the environment
unchanged. It models no specific helper library, BTF resolver, tail-call
transfer or kernel execution. Wide relocation is a pure configuration lookup
at execution time. Linux [resolves pseudo loads][reloc] during loading,
treats direct map offsets as bounded unsigned values and uses tag 3 for
BTF symbols. The VM uses the RFC's signed second immediate and platform
variable abstraction. Code addresses use Linux's [relative base][code].
The VM models the RFC RMW set. Linux [acquire/release extensions][atomic]
and internal rewritten opcodes are outside this profile.

**Legacy packet access.** Following Linux's [packet lowering][legacy] and
[read helpers][reads], the model uses network byte order, R0 for the result
and scratch R1–R5. IND adds modulo 2³². The signed offset must be nonnegative
and the full span present. Otherwise the current frame returns zero. The
packet is an explicit byte list. The model omits the R6 socket-buffer context
requirement, negative header offsets, fragmented buffers and metadata.
Ordinary context and packet pointers can instead be represented in memory.
Coherence with the separate packet list is the environment's responsibility.

## Evidence

`step_iff` and `run_iff` characterize the relations by existence of a driver
using only permitted replies. Equality includes the full state, even on
exhaustion. `run_mono` transports runs to a larger environment.
`run_stop_add` preserves a terminal result with additional fuel.
`runBytes_encode` and `RunBytes_encode` transfer executable results and
relational runs across encoding for programs whose instructions all satisfy
the ISA's `wellFormed profile features` predicate. `runBytes_bind` and
`RunBytes_bind` extend this to symbolic helper and kfunc identifiers.
The platform bindings need not be injective. The symbolic environment
interprets each target via the same bindings. The proofs use the ISA
stream inverse and preservation of fetch positions under substitution.

`coreStep_preserves` covers packet and shared metadata for every core
instruction. `store_inside`, `store_outside`, `frame_other`, `resume_saved`,
`leave_caller`, `alu32_bound` and `alu_zero_divisor` give local contracts.
[Tests](../../../Silmaril/Machine/BPF/Extended/Tests.lean) include
kernel-checked executions and two permitted outcomes of one helper/kfunc
program. These proofs concern the Lean model. No equivalence to a kernel,
JIT, or independent formalization of the RFC is claimed.

With the repository toolchain and dependencies, run

```sh
lake --wfail build +Silmaril.Machine.BPF.Extended.Thms +Silmaril.Machine.BPF.Extended.Tests
```

## Sources

[RFC 9669, *BPF Instruction Set Architecture (ISA)*, October 2024][rfc].
SHA-256 of the [RFC Editor text][text] is
`54f2d19798d73937befd63ebf7fa65f1a2f1d4a5be29404fb641ca73bb8a1469`.
All Linux links below pin v6.18, commit
`7d0a66e4bb9081d75c82ec4957c50034cb0ea449`.

[rfc]: https://www.rfc-editor.org/rfc/rfc9669.html
[text]: https://www.rfc-editor.org/rfc/rfc9669.txt
[groups]: https://www.rfc-editor.org/rfc/rfc9669.html#section-2.4
[alu]: https://www.rfc-editor.org/rfc/rfc9669.html#section-4.1
[jumps]: https://www.rfc-editor.org/rfc/rfc9669.html#section-4.3
[memory]: https://www.rfc-editor.org/rfc/rfc9669.html#section-5.1
[wide]: https://www.rfc-editor.org/rfc/rfc9669.html#section-5.4
[packet]: https://www.rfc-editor.org/rfc/rfc9669.html#section-5.5
[abi]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/Documentation/bpf/standardization/abi.rst
[uapi]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/include/uapi/linux/bpf.h
[stack]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/include/linux/filter.h#L99
[depth]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/include/linux/bpf_verifier.h
[reloc]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/verifier.c#L20556-L20644
[code]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/verifier.c#L3446-L3449
[atomic]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/core.c#L2136-L2236
[legacy]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/net/core/filter.c#L9003-L9038
[reads]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/net/core/filter.c#L230-L317
