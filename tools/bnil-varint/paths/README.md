# Full-range BNIL varint path check

For a fixed input and entry mode, the three imported programs agree with one
common description of the entire run. This is an **SMT-backed check** over
all 64-bit words. Lean proves several local lemmas. The full result still
trusts the path walker, its SMT encoding and Z3.

## Replay

Use the repository [Lean toolchain](../../../lean-toolchain) via Elan, a
native Lean build environment, Python 3.10+ (stdlib) and Z3 on PATH or set
`Z3_BIN` to its path. Tested with Z3 4.13.0. From the repository root run

```sh
python3 -B tools/bnil-varint/paths/check.py
```

To retain the summaries, queries and answers and replay just the solver
step, choose a new directory and run

```sh
out=$(mktemp -d)/evidence
python3 -B tools/bnil-varint/paths/check.py --out "$out"
for suite in paths controls; do
  "${Z3_BIN:-z3}" -smt2 "$out/$suite.smt2" > "$out/$suite.replay" || exit 1
  diff -u "$out/$suite.answers" "$out/$suite.replay" || exit 1
done
```

The [driver](check.py) checks both [fixture hashes](../fixtures/SHA256SUMS),
builds this local Lake package with warnings as errors, regenerates in a fresh
directory, audits the matrix and obligation labels, then checks every named
solver response in order. Unknown, extra or missing answers fail. Timeouts
are 240 seconds for the build and 60 seconds per other subprocess. No SDK,
Sail, VeIR, root project build or Python solver binding is needed.

## What the relation observes

[Main.lean](Main.lean) calls [`importTier`](../Import.lean) on the archived
JSON. The input to symbolic execution is each validated Lean `Program`.
The [fixture ABI](../Varint.lean) fixes frame `0x4000`, empty initial memory
and trace, and three consecutive invocations with fresh locals. Each gets
141 source steps including tail transfers. Memory and trace persist.

| Tag | Operation | Observation |
| --- | --- | --- |
| 0 | Public `sqlite3PutVarint` or direct `putVarint64` | Count, buffer, all scratch traffic |
| 1 | `sqlite3GetVarint` on that buffer | Count, reads, eight-byte little-endian store of the input |
| 2 | `sqlite3VarintLen` on the original input | Measure return, no memory events |

Compare the same mode across LLIL, MLIL SSA and HLIL SSA. At 128, public
entry has five events and direct entry has eleven. Both encode `81 00` in
hex. The observation includes every event in order (tag, load/store, address,
width and value), the three returns and every optional final byte in buffer
`0x1000+9`, result `0x2000+8` and scratch `0x3ff6+10`. An untouched cell
differs from a cell containing zero.

The cuts are 0, powers of two with exponents 7, 14, …, 63, then 2^64.
For one-based band k the expected returns are `(min(k,9), min(k,9), k)`.
At 2^63 the last return increases to ten while the codec still uses nine
bytes. [The common specification](Paths/Observation.lean) constructs bytes
from seven-bit groups, with eight low bits in the ninth byte of a wide
encoding. It also specifies scratch fill, continuation-bit fixup and reverse
copy on the paths that use them. The decoder consumes the actual symbolic
encoder state. There is no arbitrary input buffer or malformed decode claim.

## Why one path per band suffices

1. [Symbolic execution](Paths/Symbolic.lean) uses the low endpoint to pick
   edges and addresses. Slots and initialized bytes hold BNIL expressions
   in one input word. Parallel phis copy from the predecessor environment.
   An absent slot may flow through a dead phi. Reading it fails. Bounds,
   initialization, endianness and store widths are checked on each access.
   Unsupported operations, traps and budget exhaustion fail.
2. The abstract state fixes the control path, initialized addresses and
   chronological event metadata. A structural mismatch fails immediately.
   At any input in the band, a first divergence must change a guard or
   effective address. [The QF_BV query](Paths/SMT.lean) searches for **any**
   such change or any wrong return, event value or initialized byte.
   Only the unsigned interval constrains the input. Guard and address
   equalities occur inside the negated conjunction, never as assumptions.
   Thus the check includes path stability and successful completion.
3. For every tier and mode the same specification is used on each band.
   Equal observations follow through this common result even when block
   sequences and local slots differ. No cross-tier lockstep is required.

Each normal record gives `sat` (inhabited band), `unsat` (no divergence or
observation mismatch), then `unsat` (no sampled transfer mismatch). The last
query compares every distinct emitted circuit node with [BNIL
`eval`](../../../Silmaril/Machine/BNIL/Defs.lean) at both endpoints and the
midpoint. Nodes are zero-extended 64-bit words, with masks at narrowing
operations, sign extension for signed operations and full shift counts.
Separately, production `runInvocations` is compared with the symbolic run and
specification at those points and all 37 existing fixture cases, deduplicated
within each path. These concrete checks guard against implementation errors.

| Normal replay | Result |
| --- | ---: |
| Tier × mode × band | 3 × 2 × 10 = 60 |
| Concrete interpreter comparisons | 198 |
| Guard / effective address equalities | 1,263 / 1,206 |
| Maximum source steps by tag | 141 / 74 / 41 |
| Maximum events per run | 35 |

`paths.json` records inclusive bounds and witness words as decimal strings,
block visits as `[tag, function, label]`, step counts, guard outcomes,
events as `[tag, op, address, width]` (load 0, store 1), and the 27 presence
bits in region order. Each named section of `paths.smt2` contains the
corresponding symbolic expressions and labeled equalities.

## Negative controls and assurance boundary

A broken MLIL phi must fail validation. Dropping an initialized byte,
changing a tag or swapping two stores must fail structural comparison.
Two additional LLIL mutations validate and pass the ordinary witnesses.
The real interpreter confirms the changes at the planted inputs.

| Mutation | Tested path | Unique failing word in that band |
| --- | --- | ---: |
| Disable the two-byte fast path for one word, preserving returns and buffer/result bytes but increasing events from 5 to 11 | Public, band 2 | 129 |
| Increment a wide store payload for one word | Helper, band 9 | 2^56 + 42 |

Each control requires `sat, sat, unsat, unsat`. The extra check excludes the
planted word while keeping the mismatch assertion, establishing uniqueness
in that band. The last check still validates sampled subterms.

[Checks.lean](Paths/Checks.lean) proves coverage for every UInt64, pins the
invocation adapter and valid layout, proves definedness and width/value
preservation for successful expression substitution under related slots,
and connects symbolic byte extraction to `byteAt`. A kernel proof of the
whole result would also need to relate each path transition to `run` and
certify the bit-vector obligations. Here those steps rely on the executable
Lean code, compiler/runtime, driver and solver. The [preserved
lift](../fixtures/PROVENANCE.md) and importer are trusted inputs. The ELF
is checked for provenance only. This check does not establish SDK or native
semantics, a general translation theorem, or execution of either backend.
