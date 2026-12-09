# BPF in Lean

What does a filter return, and can it fault? These are separate questions.
The [packet filter below](#follow-a-packet-filter) answers both for the same
bytes. Other results cover maps, callbacks, concurrent execution and changes
in data layout.

The targets are [RFC 9669](https://www.rfc-editor.org/rfc/rfc9669.html)
for the instruction set and [Linux v6.18](https://github.com/torvalds/linux/tree/7d0a66e4bb9081d75c82ec4957c50034cb0ea449)
for platform conventions. The theorems relate Lean models. **Equivalence to
the Linux verifier, interpreter, JITs and loader is unproved.** Each topic
documents its supported inputs, observations and public sources.

## Entry points

* [Defs](../../../Silmaril/Machine/BPF/Defs.lean) exports specifications and
  executable definitions. Import `Silmaril.Machine.BPF.Defs` for the full
  interface or a single topic such as `Silmaril.Machine.BPF.Classic.Defs`.
* [Thms](../../../Silmaril/Machine/BPF/Thms.lean) exports public results.
  Names below omit the prefix `Silmaril.Machine.BPF.`. The topic's
  `Thms.lean` gives the exact quantifiers and hypotheses.
* [Checks](../../../Silmaril/Machine/BPF/Checks.lean) gathers regression
  modules from the public tree. The [check script](check.sh) also covers
  vectors in the proof tree. Neither umbrella imports the test root.

## Follow a packet filter

The [four classic instructions](../../../Silmaril/Machine/BPF/Demo/Defs.lean)
read the first two packet bytes in network order and compare them to
`0xcafe`. The socket verdict is 64 on a match and zero otherwise. A short
packet causes a defined classic drop, also observed as zero.

```text
classic instructions ────── compile ─────────────► extended instructions
        │ little-endian encode                            ▲ strict decode
        ▼                                                 │
   classic bytes ──────── compileBytes ───────────► big-endian eBPF bytes
                                                          │
                                              Safety.checkBytes accepts
                                                          │
                                                          ▼
                                            decoded program is fault-free

Classic.eval on packet ──── socket verdict ───────► unsigned 32-bit value
        │ corresponding entry                             │ zero extend
        ▼                                                 ▼
Extended.runBytes on packet ─── exit word ────────► unsigned 64-bit value
```

In [Demo.Thms](../../../Silmaril/Machine/BPF/Demo/Thms.lean),

* `Demo.accepted` checks the source, byte translation, target decoding and
  safety checker acceptance by kernel reduction. Only the optional legacy
  packet instructions are enabled. The checker gets 32 worklist steps.
* `Demo.safe_and_agrees` combines `Translation.compileBytes_commutes`,
  `Translation.compile_correct` and `Safety.checkBytes_sound` through that
  **same decoding**. Fault freedom covers every bounded relational run
  from standard entry. For every flat packet and VM budget of at least
  27 steps, the byte VM exits with the zero-extended classic verdict.
* `Demo.verdicts` computes the exit words for `ca fe`, `fe ca` and `ca`.
  The results are 64, 0 and 0. The checker budget and VM budget count
  different operations.

For arbitrary typed inputs the upper diagram includes compiler rejection.
The lower diagram requires successful compilation, the packet profile and
enough fuel. It compares verdicts, discarding differences in drop reasons,
execution traces and final states. Checker acceptance of the emitted
program is a separate obligation.

## Reading map

| Question | Topics and representative results |
| --- | --- |
| What do the bytes mean? | [ISA](ISA.md) gives canonical records, slots and both byte orders. [Classic](Classic.md) proves `Classic.checkBytes_sound`. [Extended](Extended.md) connects byte and typed execution with `Extended.runBytes_encode`. [Linux](Linux.md) embeds the base VM and adds acquire/release, arena casts and `may_goto`. |
| How much classic BPF translates? | [Translation](Translation.md) covers a restricted packet profile without calls. [PlatformTranslation](PlatformTranslation.md) covers every classic-verified filter with a specified reader. `PlatformTranslation.agrees_with_core` compares their verdicts on the common domain. [SocketBridge](SocketBridge.md) adapts filters without packet loads to the socket host. |
| What does acceptance guarantee? | [Verifier](Verifier.md) defines the acceptance order and certificate checks. [Safety](Safety.md) instantiates them on Extended. [Comparison](Comparison.md) proves `Comparison.pruneBytes_exact` relative to a forward checker and `Comparison.check_incomplete` for semantic safety. [CallSafety](CallSafety.md) checks calls and bounded reads under an environment contract. |
| What changes with more threads? | [Model](Model.md) orders sets of behaviors. [Semantics](Semantics.md) connects both VMs to profiles and models shared-world scheduling. [Isolation](Isolation.md) separates thread stacks. `Isolation.concurrent_sound` covers every interleaving of Safety-checked threads. |
| How does a program interact with its hook? | [Programs](Programs.md) describes contexts, permissions and verdicts. `Programs.has_hook` covers all 32 concrete program types. [Host](Host.md) monitors VM steps. `Host.runBytes_sound` relates successful runs to a permitted invocation. [Tail](Tail.md) models program-array transfer with `Tail.invoke_bound`. |
| What can a map operation change? | [Maps](Maps.md) covers declarations and eight ordinary kinds. [SpecialMaps](SpecialMaps.md) gives per-kind operations for the remaining codes, including longest-prefix matching and ring reservations. [MapBridge](MapBridge.md) connects section bytes, helper effects and traversal. [Syscall](Syscall.md) models shared descriptors, ID and batch operations. `Syscall.abi_call` relates wire and structured calls. |
| When do loops finish? | [Loops](Loops.md) models counted loops, helper callbacks and iterator lifetimes. [Iterators](Iterators.md) specializes open-coded and sequence-file traversal. [LoopBridge](LoopBridge.md) connects a countdown, unrolled code and a helper example to VM execution. `LoopBridge.unrolling` accounts for the different final program counters. |
| What survives a layout change? | [BTF](BTF.md) parses and validates type graphs and extension records. [Core](Core.md) resolves and patches CO-RE relocations. [Portable](Portable.md) proves that a particular relocated field read preserves its result. |

## Two orders, two meanings of soundness

A verifier is compared by **which programs it accepts**. Inclusion gives
soundness relative to a chosen reference set. Reverse inclusion gives
completeness. Union and intersection give the bounds in the lattice of
acceptance sets (`Verifier.union_eq_sup`, `Verifier.intersection_eq_inf`).
For the worklist, `Comparison.verify_exists_iff` characterizes acceptance
at some budget by existence of a finite certificate. A certificate can
require both arms of an abstract branch even when one is impossible at run
time. Relative completeness does not imply acceptance of every safe program.

A VM profile records support and **which behaviors are possible on each
input**. A refinement supports every program of the specification and
restricts its behaviors there. For the complete lattice on profiles, see
`Model.Profile.sup_refines` and `Model.Profile.refines_inf`. Safety against
undefined behavior transfers along refinement on the specified domain.
An empty behavior set can satisfy a universal safety property vacuously.
See the nonemptiness results in Semantics and Isolation. A finite run out
of fuel is not evidence of divergence. Unranked safety allows cycles.
`Safety.checkRankedBytes_exits` additionally requires a decreasing rank.

## Where the models compose

For a field that moves and grows from 32 to 64 bits, the following paths
give the same exit word (`Portable.field_read_commutes`).

```text
source bytes + source layout ── CO-RE ──► target bytes + target layout
              │ execute                                 │ execute
              ▼                                         ▼
       source exit word ════════════════════════ target exit word
```

The two memories must satisfy `Portable.FieldAt` for the same unsigned
value, with readable aligned spans and a representable offset. This
result concerns one family of layouts and programs. Section preservation
alone (`Core.section_preserves`) says nothing about arbitrary program results.

Other interfaces have boundaries that matter for composition.

* Both classic compilers expect the low 32 bits of **packet length** in
  R1 at `Translation.entry`. Host supplies a **context pointer** in R1
  and disables legacy packet loads. `PlatformTranslation.HostContract`
  requires terminating replies on failed reads that Host cannot supply.
  Safety rejects reachable calls and ordinary memory loads through R1.
* `SocketBridge.runBytes_correct` bridges the entry conventions for
  classic-verified filters without ABS, IND or MSH. It prefixes a load
  of `__sk_buff.len` from the modeled context, initialized with the
  classic length word. The host records one read and returns drop or
  capture according to the classic verdict. The prefix is outside
  Safety's accepted fragment. The packet-reading Demo above is outside
  SocketBridge's domain.
* CallSafety excludes undefined behavior under its contract but permits
  specified external failures. `CallSafety.lookupBytes_noFault` discharges
  that contract for a ready, fixed map with the key as input. General
  external replies can replace memory, including caller stack bytes.
  Descriptor, helper, hook and tail-call models have distinct lifetime
  and permission assumptions.
* Isolation uses instruction interleavings and private stacks.
  `Semantics.sharedProfile` shares the whole memory. Neither establishes
  Linux weak-memory ordering, race freedom, fairness or safety of arbitrary
  concurrent map operations. Sequential map invariants and loop bounds
  do not supply those proofs.

There is no general theorem composing ELF loading, relocation, Linux
verification, hook attachment, helper effects and concurrent execution.

## Reproduce the checks

From the repository root, use the [pinned Lean toolchain](../../../lean-toolchain).
To check just the example, run these commands in the root Lake project.

```sh
lake --wfail build +Silmaril.Machine.BPF.Demo.Thms
lake env leanchecker --fresh Silmaril.Machine.BPF.Demo.Thms
```

For both BPF trees, choose either build path.

```sh
# Lean and GNU Make, clean temporary output, no Lake dependencies
JOBS=4 bash docs/projects/bpf/check.sh lean

# Repository Lake project with its pinned dependencies and incremental cache
bash docs/projects/bpf/check.sh lake
```

The plain build uses `lean --deps`, `-DwarningAsError=true` and
`-DautoImplicit=false`. Both paths run `leanchecker --fresh` independently
on Checks and the Isolation, Model and Semantics vectors. The audit loads
private declarations, compares the combined imports to the source files
and rejects proof or test imports in Defs. It runs `Lean.collectAxioms` on
each stored BPF declaration, allowing only `propext`, `Classical.choice`
and `Quot.sound`. Counts include generated declarations. Anonymous
examples are checked during elaboration. Run `make check-source` for
repository layout and source checks, or `make check` for the full project.

Literal fixture bytes are included in the Lean build. For independent
offline regeneration, see the compiler inputs, commands and hashes for
[BTF](BTF.md#verification), [map sections](MapBridge.md#offline-reproduction),
[map layouts](Maps.md#reproduce-the-checks), [hashes](SpecialMaps.md#verification)
and [syscall prefixes](Syscall.md#offline-checks). The
[userspace libbpf comparison](Portable.md#offline-libbpf-comparison) checks
two successful moves, a missing field and an out-of-range offset. These
finite comparisons require no live kernel loads and establish no general
equivalence to the C implementations.
