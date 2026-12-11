# VeIR execution of the short SQLite varint codec

For the [SQLite 3.50.4 fixture](../codec/README.md), the
[theorems](ShortVeir/Thms.lean) derive successful execution of the
[emitted function][candidate] through VeIR's [`interpretFunction`][interpreter].
They equate its complete short-call observations with those of the
[independent Sail x86 specialization][oracle]. No target execution,
block agreement or result is an input to these theorems.

| Call | Domain | Ordered events | Returned count | VeIR blocks |
| --- | --- | --- | ---: | ---: |
| Put | 0 ≤ x < 128 | Store x at 16 | 1 | 10 |
| Put | 128 ≤ x < 16384 | Store x mod 128 at 17, then 128 + ⌊x/128⌋ at 16 | 2 | 19 |
| Get | a < 128 | Read a at 16, store a at 32 | 1 | 15 |
| Get | a ≥ 128, b < 128 | Read a at 16, read b at 17, store (a − 128) × 128 + b at 32 | 2 | 26 |

Both input digits are bytes. A one-byte get ignores byte 17. All 128
overlong pairs beginning with hex 80 consume two bytes. Each result
store writes eight initialized little-endian bytes, including high zeros.

## Reproduce

Use a Linux checkout with Bash, Git, Python 3.10+, GNU coreutils, elan,
a C toolchain, pkg-config and GMP development headers. From the root, run

```sh
tools/ghidra-varint/short-veir/check.sh --out /tmp/short-veir
```

Choose a new directory or omit `--out`. The retained files are
`program.mlir`, six edited inputs, block and operation IDs, and the
generated Lean frame, edge and rejection proofs. This standalone check
always runs `leanchecker --fresh ShortVeir.Checks`. It builds outside
the root Lake project and leaves the pinned sources unchanged.

- The [emitter][candidate] and [bounded runner][runner] come from
  `afc39bf533f2790e3b013983824d2e43bd021895`. The emitter input is
  regenerated from the candidate's checked codec via its `Cases.lean`
  and pinned Lean nightly.
- The [oracle][oracle] comes from `f006cef5449e872c28e5f3961374860f52446f61`.
  The script checks that both revisions contain identical codec modules
  and hex text, then checks the oracle's fixture checksums.
- [VeIR][veir] uses `4888294eb0bd4acba85ba530f57408b356160f05`, its
  Lake manifest and Lean 4.35.0-rc4. Git fetches missing revisions.
  Set `VEIR_DIR` to reuse a clean checkout at that pin. The default
  cache is under `${XDG_CACHE_HOME:-$HOME/.cache}/ghidra-varint`.
  With manually installed toolchains, put the nightly on `PATH` and
  set `VEIR_BIN` to the absolute path of the 4.35.0-rc4 bin directory.

The SHA-256 of the MLIR bytes is
`14ef8954d70222b4b3b241f9db8eea2e601fc5216e1d251fe73c3f142b816934`.
For the older Lean kernel, [stage.py](stage.py) factors the proof of
`parsed_fixture` in the temporary oracle archive. Conversion identifies
the original included string with `String.ofList` of literal characters.
Rewriting `String.toList_ofList` avoids a costly UTF-8 reduction. Every
definition, theorem statement and fixture byte stays the same.

## What is checked

1. [Reify](ShortVeir/Reify.lean) reads the verified VeIR context, with
   unregistered dialects disabled, into literal [typed data](ShortVeir/Shape.lean).
   [Binding](ShortVeir/Binding.lean) proves the function signature,
   260 blocks, 5,229 body operations and the complete first/next chains
   through their ends. The function is named `codec`.
2. [Inspect](Inspect.lean) parses again and decides `Bound` on that same
   context before calling the upstream interpreter. It compares the
   function, region and entry, block IDs and argument types, operation
   IDs and kinds with properties, attributes, region counts, result
   types, ordered operand and successor pointers, and linked lists.
   The helper and padding are included. The positive check uses five
   boundary round trips and an overlong get with prefilled result bytes.
3. [propose.py](propose.py) proposes symbolic SSA frames, path indices
   and proof terms. [Execution](ShortVeir/Execution.lean) checks
   argument installation, lookups, result types, every reached operation
   through upstream `interpretOp'`, and the actual terminators.
   [Path](ShortVeir/Path.lean) transfers these checks to `interpretBlock`,
   the CFG and the function. Every retained SSA binding must be supplied
   by the preceding block. Unavailable operands cannot justify an edge.
   [Plans](ShortVeir/Plans.lean) discharges all branch, load, store and
   return obligations using [bit-vector](ShortVeir/Calls.lean) and
   [native memory](ShortVeir/Memory.lean) lemmas. The proposed frames
   and arithmetic simplifications have no authority to change the target.
4. [Negative controls](negatives.py) edit the put branch, a shadow
   store, the get result pointer, event field order, return slots and a
   scratch read at PC 59. Each edited graph must verify and fail the
   structural comparison. Lean proves a closed inequality for each
   edited row. [Checks](ShortVeir/Checks.lean) also rules out reversed
   stores and a count of one on overlong zero. It audits transitive
   dependencies against `propext`, `Classical.choice` and `Quot.sound`.

## Observation and continuation

See [Defs](ShortVeir/Defs.lean) for the relations and
[Representation](ShortVeir/Representation.lean) for the memory invariant.

- The native ABI uses entry 192 or 272, buffer 16, result 32, stack
  pointer 72, base 0 and length 80. Two successive 80-byte allocations
  give data at 65536 and flags at 65632. Absent data is poisoned with
  a zero flag. Initialized data has zero poison and a flag of 255.
  `representable` constructs a witness for every array of at least 80
  cells. Larger arrays use this same 80-byte window and an untouched
  external suffix. The theorem does not pass a larger native length.
- `put_one`, `put_two`, `get_one` and `get_two` specify the exact native
  post-memory, ordered event vectors, block counts, status zero and
  returned count. All 15 result fields are nonpoison integers. The
  object list and globals persist. `save` changes only the stated data
  bytes and their flags. No initial result or scratch value is required.
- The top-level interpreter returns memory and values. `Walk` records
  each five-argument block entry in the same deterministic execution.
  `Walk.unique` rules out an alternative tape. [History](ShortVeir/History.lean)
  relates it to the original bounded runner. `replay` proves identical
  history, terminal state and results for any fixed marker predicate
  when both budgets are at least 26. This sufficient bound counts every
  block and is independent of the runner's finer instruction charging.
- `Reports` appends only these fresh decoded events to the original
  prefix and checks the whole returned data window, flags and suffix.
  The tape is a Lean list with no fixed output capacity. Shadow accesses
  implement initialization and do not add caller events. The register
  suffix is outside the oracle comparison. Every subsequent call starts
  with fresh SSA variables and re-enters the given ABI.
- `execution` works for **any** representing memory under the oracle's
  `Backing` and `Input`. `call_iff` and `runs_iff` give equality of
  completed behaviors at each scoped input. `completed` proves existence.
  `threaded_iff` passes the actual post-memory into the next call,
  including along either branch of a finite choice. `roundtrip` recovers
  the word in the last event and all eight native result bytes and flags.
- `inclusions` gives both directions of behavior-set inclusion on the
  inhabited `ready` domain. `short_order` and `pcode_order` preserve
  and reflect pointwise inclusion between two programs. `strict_pair`
  shows that adding a choice of two different words with identical
  counts can strictly enlarge the set of complete observations.
  `short_sequence_mono` permits substitution using source inclusions
  and proves the ready invariant at the join. The more general
  `sequence_mono` requires the prefix to reach the suffix domain.
  These orders keep the inputs fixed. They do not extend the input
  domain. Budget stability is the separate `replay` result.

## Trust boundary

**Target.** The kernel proves execution on any upstream well-formed
context satisfying structural `Accepted` for the literal graph. This
is the only target premise. The file read, digest, parser, verifier,
reifier and compiled context comparison are external. There is no
kernel theorem that parsing a file produces a well-formed context
with this inspection. Source locations, use lists and unrelated context
objects are outside the comparison. The results concern the pinned Lean
interpreter, including its default RV64 data layout for LLVM operations.
They do not certify native compilation, another ABI or the JSON runner.

**Source.** ISA soundness is relative to [Sail's independent x86 model][model]
fetching the same fixed 784 code bytes under a Harvard architecture.
Code is immutable, with separate mutable data even at numerically
overlapping addresses. The [oracle profile and trust ledger][oracle]
specify the application view, register and flag initialization, allowed
effects, suppressed diagnostics, and the initialized return slot at
72–79 containing 4096. The oracle validates the eight RET reads.
VeIR abstracts return linkage. Only the ordinary data events enter the
shared observation. Neither side proves a machine caller restores the
profile for another invocation.

The formal comparison reaches `CodecOracle.invoke` on the pinned Lean
snapshot. Connecting its rows to Sail still trusts the model, Sail-to-C
translation, restricted C evaluator, runtime and memory adapters,
specialization, enumeration and reification. The parent documents a
separate external extraction and compression check. This command does
not repeat it. Agreement with another lift or a SQLite specification
alone establishes no ISA fidelity. No general lifter, compiler, relocation,
hardware, trap, fault, helper, long-input or self-modifying-code theorem
is claimed.

[candidate]: https://github.com/hiloopai/silmaril-lean/tree/afc39bf533f2790e3b013983824d2e43bd021895/tools/ghidra-varint/backends/codec/veir
[runner]: https://github.com/hiloopai/silmaril-lean/blob/afc39bf533f2790e3b013983824d2e43bd021895/tools/ghidra-varint/backends/codec/veir/CodecRunner.lean
[oracle]: https://github.com/hiloopai/silmaril-lean/blob/f006cef5449e872c28e5f3961374860f52446f61/tools/ghidra-varint/codec-oracle/README.md
[veir]: https://github.com/opencompl/veir/tree/4888294eb0bd4acba85ba530f57408b356160f05
[interpreter]: https://github.com/opencompl/veir/blob/4888294eb0bd4acba85ba530f57408b356160f05/Veir/Interpreter/Basic.lean
[model]: https://github.com/rems-project/sail-x86-from-acl2/tree/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model
