# VeIR certificate for SQLite varint length

For the [SQLite 3.50.4 length fixture](../../../README.md), VeIR's
`interpretFunction` returns the least positive number of seven-bit groups
needed to hold any `UInt64`. Zero takes one group. Inputs with bit 63 set
take ten. The [specification](../../../../../Silmaril/Machine/Ghidra/Varint/Count.lean)
counts groups independently of the instruction stream. SQLite's wire
encoding uses at most nine bytes. The certificate relates VeIR execution
to raw Ghidra p-code and Silmaril's lowered CFG.

## Reproduce

On Linux, install elan, Git, Bash, Python 3.10+, GNU coreutils, a C toolchain,
`pkg-config` and GMP development headers. Run from the repository root.

```sh
./tools/ghidra-varint/backends/veir/Length/check.py --fresh --out /tmp/veir-length
```

Use a new output directory. Omit `--out` to discard the files. Omit
`--fresh` to skip the extra kernel replay of the full import closure.
The build itself always checks the proofs with warnings fatal.

The check uses the [local backend project](../../lakefile.toml) and the
[existing VeIR runner](../run.sh). The first run fetches
[VeIR at 4888294](https://github.com/opencompl/veir/tree/4888294eb0bd4acba85ba530f57408b356160f05),
its pinned dependencies and both Lean toolchains. To reuse a clean checkout
at that commit, set `VEIR_DIR`. The VeIR build uses Lean v4.35.0-rc4 and
stages its sources under the checkout's ignored `.lake` directory. The
Silmaril toolchain and both dependency manifests stay unchanged.

The retained files are `length.json`, `length.mlir`, `length.expected.jsonl`
and `length.veir.jsonl`. The latter two must agree byte for byte on 48 cases
and 705 completed instructions. The MLIR is the same file used for that
replay. Its SHA-256 is
`a17b65e6a8ff3f7494bc1b4416cf18c8f9feea87de49a9bd7bcc96e78532edb4`.

## What identifies the target

1. [Inspect](Fixture.lean) the verified VeIR context through its own
   [accessors](Shape.lean). Read the function name and signature, body,
   entry, block argument types, operation kinds with all properties,
   result types, ordered SSA operands and ordered successors. Check bounds,
   attributes, region counts and the first and next pointers through the
   ends of the operation and block lists. The certificate covers all ten
   blocks and 186 operations, including both returns and unreachable padding.
2. [Reify](Reify.lean) the actual field values as a literal typed `Image`
   during elaboration. [`emitted_exact`](Emitted.lean) proves the closed
   equality `emitted = expected` by kernel conversion. The elaborator supplies
   data only. The standalone check forces a new elaboration from MLIR even
   with a warm Lake cache.
3. [Parse again](Check.lean) with verification enabled and unregistered
   dialects disabled. Decide `inspect ctx.raw fn = emitted` on that
   context. This structural equality is the **only target premise** of
   the interpreter theorems. The context, operation and successor pointers
   used in the conclusions belong to VeIR.

[The regression checks](check.py) change the shift amount, the shift's
`isExact` property, the back edge, the return operands, flag order, an
unused padding operation and the function name. Each edit must pass VeIR
verification, fail the direct context comparison and fail the closed Lean
equality on fresh elaboration. The runner also requires VeIR to reject a
missing terminator. The digest is checked separately from these tests.

## Public guarantees

The [theorem header](Thms.lean) uses the namespace `GhidraReplay.Length`.
The [observation definitions](Defs.lean) specify the register order and
how completed prefixes are compared.

| Theorem | Conclusion |
| --- | --- |
| `layout`, `valid`, `header` | Raw PC order, distinct block IDs, operation count, valid block pointers and a function with one body. |
| `step`, `blocks_agree` | The raw p-code step and the VeIR block step both succeed and agree on all seven outgoing values and the return or branch. VeIR memory is unchanged. Register bounds are preserved and all successors stay in the graph. |
| `trace_eq`, `cfg_trace_eq` | From any listed PC, for any fuel and existing trace prefix, VeIR agrees with the raw p-code and the lowered Silmaril CFG. The trace records the executed block and post-state RDI, RAX, CF, OF, SF, PF, ZF. Exhaustion retains exactly the completed prefix. |
| `finished` | At entry, any fuel of at least 32 suffices, including the return. Bounded replay and upstream `interpretBlockCFG` succeed with the same final state, unchanged memory, RDI zero and RAX equal to `groups 10 r.rdi`. |
| `function_eq`, `length_eq` | The actual top-level `interpretFunction` succeeds with arbitrary memory. For every `UInt64`, return slot 1 contains `measured x` as a non-poison i64. [`group_count`](../../../../../Silmaril/Machine/Ghidra/Varint/Thms.lean) proves minimality. |

The general register theorems require only that RDI and RAX fit in 64 bits
and each flag fits in eight. Noncanonical flag bytes are allowed. Block
execution admits any initial VeIR variable map and memory. The upstream
function interpreter starts with an empty variable map.

[Transfer](Proofs/Transfer.lean) connects evaluation of the certified rows
using upstream `interpretOp'` to upstream `interpretBlock`. It proves that
SSA lookups, argument and result type checks, and the linked operation
sequence yield the stated control action. [Steps](Proofs/Steps.lean) and
[Bridge](Proofs/Bridge.lean) reduce the concrete rows and the original
[`Varint.code`](../../../../../Silmaril/Machine/Ghidra/Varint/Fixture.lean)
and equate their register formulas. [Correctness](Proofs/Correctness.lean)
composes those steps around the loop and discharges
[`BlocksAgree`](../Sound.lean). [Function](Proofs/Function.lean) derives the
entry and result through the function's region. The [audit](Audit.lean)
rejects any transitive axiom in either public theorem module outside
`propext`, `Classical.choice` and `Quot.sound`.

## Boundary

[ISA soundness](../../README.md#isa-soundness) would require agreement with
Sail's independent x86 model fetching and decoding the same
[fixture bytes](../../../length.hex) under a Harvard architecture.
Code is immutable and data memory is separate and mutable, excluding
self-modifying code. The certificate proves neither this ISA relation
nor the Harvard memory separation. Unchanged VeIR memory is a property
of the length graph, which has no data loads or stores.

The kernel proves equality of the **reified graph** and proves execution
for any upstream `WfIRContext` with that inspection. The inspection covers
the function fields used by the interpreter. Source locations, use-list
bookkeeping and unrelated context objects are outside the equality.

The file read, partial upstream parser, verifier, reifier and compiled
context comparison run outside the kernel. The kernel does not prove that
parsing the MLIR bytes yields a particular context. The check exercises
that connection and records the exact bytes. The result is specific to
this artifact and the pinned [VeIR interpreter](https://github.com/opencompl/veir/blob/4888294eb0bd4acba85ba530f57408b356160f05/Veir/Interpreter/Basic.lean).
It gives no general emitter, parser or native compiler correctness theorem.
The source model starts at the checked p-code snapshot and assumes valid
return linkage. C compilation, instruction lifting, concrete stack behavior
and the put/get codec are outside this proof.
