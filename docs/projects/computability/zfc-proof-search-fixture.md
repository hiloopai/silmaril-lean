# Wade’s 549-state ZFC proof-search machine

`Silmaril.Computability.BusyBeaver.ZFC549.Defs` supplies the exact binary table
generated from Andrew J. Wade’s `zf2.nql` at commit
`5d676aec074a94f598959cb3b7733a8f7781762f` of Stefan O’Rear’s
`metamath-turing-machines` project. The project’s MIT notice is retained with
the fixture. The pinned input SHA-256 is
`2b5cdcc71809ccfd8077a2f21e5dd78d4e32bffabe77468f15f76b80dea797ee`.
The generated [literal table](../../../data/busy-beaver/wade-zfc549/machine.tm)
has 549 lines and 40,002 bytes, with SHA-256
`7f00dd5803bbb329e2e3bac9b7a7bb1724fca7e7baf833a35d41f7040e2af0ff`.
The fork’s checked-in `sample_out/zf2.tm` is the older 748-state table.
[Wade’s pinned source](https://github.com/andrew-j-wade/metamath-turing-machines/blob/5d676aec074a94f598959cb3b7733a8f7781762f/zf2.nql) ·
[Upstream MIT notice](https://github.com/andrew-j-wade/metamath-turing-machines/blob/5d676aec074a94f598959cb3b7733a8f7781762f/LICENSE) ·
[Older sample](https://github.com/andrew-j-wade/metamath-turing-machines/blob/5d676aec074a94f598959cb3b7733a8f7781762f/sample_out/zf2.tm)

K230 was considered first. Its `k230.tm` matches the pinned release’s
SHA-256 and its external Rocq theorem relates blank-tape halting to a finite
refutation of `StandardZFC`. The release specifies license scopes for
particular dependencies and leaves reuse terms for the K230 table
unspecified. This fixture uses Wade’s licensed project output. ZF192’s
published Lean theorem concerns a separate first-order ZF presentation.
[K230 provenance](https://github.com/elliotglazer/k230-rocq/blob/3142e4dd980f0be12f4abb636c4ae2528afc17eb/provenance.json) ·
[K230 license scope](https://github.com/elliotglazer/k230-rocq/blob/3142e4dd980f0be12f4abb636c4ae2528afc17eb/THIRD_PARTY.md) ·
[K230 endpoints](https://github.com/elliotglazer/k230-rocq/blob/3142e4dd980f0be12f4abb636c4ae2528afc17eb/coq/tm/Correct230.v) ·
[ZF192 statement](https://github.com/jamesyc/BusyBeaver/blob/88c1fdbbddb1f9759d9a12a6345acfecfbcdcbfc/ZF192/ProofSources/ZF192/Statement.lean)

## Format and execution

Each LF-terminated line is a state label, `=`, and one
`write direction target` triple per read symbol, in read-symbol order from
zero. Fields are separated by single ASCII spaces. A write is a canonical
decimal natural, a direction is lowercase `l` or `r`, and a target is an
exact row label or `HALT`. The first row is the sole label ending in
`(entry)`. The parser checks dimensions, labels, and references and gives
each row its zero-based state index. The parser accepts arbitrary positive
dimensions, with no short-notation limit on state labels or symbol digits.
A build-time executable regression checks that rendering the parsed typed
table recovers the entire literal text, including the terminal write and
move.
[Upstream emitter and interpreter](https://github.com/andrew-j-wade/metamath-turing-machines/blob/5d676aec074a94f598959cb3b7733a8f7781762f/framework.py#L815)

There are 549 working states and 1,098 cells. The sole terminal cell is row
277, read symbol 1, at label `main()[101100111100111]`. Its source action
`1 r HALT` writes 1, moves right, and enters the uncounted terminal label.
The source starts at `0(entry)` on a bi-infinite all-zero tape with head
coordinate zero. Each nonterminal instruction writes, moves one cell, then
enters its target.

`NamedTable.toMachine` uses the existing BB convention. It erases the
terminal cell’s write and move and counts its attempted transition as the
final step. `NamedTable.toPhysicalMachine` instead preserves every source
write and move, representing working states as `some q` and the terminal
state as `none`. For physical runs start explicitly in `some 0` and stop
on entry to `none`. Counting a later BB undefined attempt from `none`
would add one step. The two views share the working prefix, and the BB halt
attempt occupies the same time index as the source action into `HALT`.
`NamedTable.step_eq_filter_physical` checks the one-step correspondence
in the Lean kernel.
[BB semantics](busy-beaver.md)

## Reproduce and check

From a checkout of the pinned upstream revision, with Python 3.13 and
`pyparsing` 2.4.7, run the upstream compiler. The table is a build-time input
here, and Silmaril does not run the upstream compiler.

```sh
PYTHONHASHSEED=1 python3 -B nqlaconic.py --print-tm zf2.nql > /tmp/wade-zfc549.tm
sha256sum /tmp/wade-zfc549.tm
```

The regression checkpoints were extracted from the pinned Python
interpreter and cross-checked using a sparse tape driven by the emitted
table. They compare the source label, absolute head coordinate and nine
symbols centered on the head at successive points through 4,096 instructions.
A separate test feeds the source’s terminal cell directly to the physical
and BB views. These finite comparisons check startup and execution
conventions.

```sh
sha256sum data/busy-beaver/wade-zfc549/machine.tm
lake build --wfail +Silmaril.Computability.BusyBeaver.ZFC549.Examples
```

When changing the pinned fixture locally, rebuild the module that calls
`include_str` so that Lean reads the new bytes.

## What a Lean proof of the search would require

Wade’s source gives a written argument for the ZFC inconsistency equivalence.
It implements a compact variant of Tarski’s S2 predicate calculus, with
equality and membership, detachment and generalization. The set axioms
emitted by the executable `main` are Powerset, Union and the combined
Infinity–Collection–Separation schema. Derivations are searched by enumerating
natural-number encodings of commands. Formulas and candidate command lists use
Cantor pairing. The stack persists between candidates, with code 0 for
`v₀ = v₀` available for padding and underflow. The executable test compares
the top with code 1. The prose identifies this code with `v₀ ∈ v₀`, but the
formula helpers give a different encoding, detailed below. Wade argues
that the intended theory and ZFC interpret one another.
[Exact source, including executable main](https://github.com/andrew-j-wade/metamath-turing-machines/blob/5d676aec074a94f598959cb3b7733a8f7781762f/zf2.nql)

### Checked source fragment

`ZFC549.Checker` uses natural-number registers and ordinary source assignment
semantics. Four consecutive unpair operations recover an opcode and three
parameters, leaving a raw continuation. A positive continuation is
decremented before its first unpair. A zero continuation ends the candidate.
`decode_pack` and `pack_decode` check both round trips. The checker takes an
incoming stack and is total on every natural payload. It runs the covered
final clause or reports the first unsupported opcode (0 through 15).
`checkCandidate_hit_iff` proves soundness and completeness for the covered
finite hit relation, including its continuation steps. It also checks the
source's code-1 test before attempting the continuation.
[Source load and dispatch](https://github.com/andrew-j-wade/metamath-turing-machines/blob/5d676aec074a94f598959cb3b7733a8f7781762f/zf2.nql#L400-L423)

The source's `cons` uses the top as the first pairing coordinate. In
`wim` the two calls to `cons` therefore produce
`pair 2 (pair consequent antecedent)`. With this constructor order
`v₁ = v₀` has code 1 and `v₀ ∈ v₀` has code 2, as the Lean examples
check. These values concern the source helpers under Cantor pairing.
The opcode for detachment is 16 in the executable selector sequence.
It pops its minor and major operands from below the provisional top.
The earlier `safety` calls can change the conclusion parameter before
this match. On a successful match, `native_detachment` reconstructs
Silmaril's scoped implication elimination from derivations of those two
well-formed premises. The theorem applies with any choice of nonlogical
axioms, including ZFC, for this single rule.
[Constructors and selector](https://github.com/andrew-j-wade/metamath-turing-machines/blob/5d676aec074a94f598959cb3b7733a8f7781762f/zf2.nql#L327-L398) ·
[Final clause](https://github.com/andrew-j-wade/metamath-turing-machines/blob/5d676aec074a94f598959cb3b7733a8f7781762f/zf2.nql#L576-L606)

When the initial opcode exceeds 16, both final `cparam` calls leave the
parameters in place and the final `select` keeps the result. The Lean
theorem `overflow_candidate_hit` checks a concrete payload
`35201709282492`, which decodes to `(17, 1, 0, 12)` with no continuation.
From an empty proof stack this payload reaches the source's code-1 test
using supplied operands. It shows why that test alone cannot certify that
the source has reconstructed a refutation. The example is one candidate
from the supplied stack. It makes no reachability assertion about the
search from the blank tape. The outer-loop analysis below checks what
stack can arrive at this candidate.
[Final clause and exit test](https://github.com/andrew-j-wade/metamath-turing-machines/blob/5d676aec074a94f598959cb3b7733a8f7781762f/zf2.nql#L584-L606)

```sh
lake build --wfail +Silmaril.Computability.BusyBeaver.ZFC549.Checker.Examples
```

### Outer-loop witness

The original opcode-17 witness with an empty incoming stack cannot occur
at the scheduled reload if the source follows the checked suffix effects.
The two cursor registers start at zero. Before the four unpairs of an iteration,
the outer loop loads `nextproof` and increments it when `prooflist` is zero,
or decrements the positive `prooflist`. `reaches_candidate` proves that
every candidate reload appears in this projected history. Its proof uses
the bound of the remaining payload by the code just decoded. The lifted
history theorem `live_or_return` ties that scheduling statement to any supplied
body with an explicit return outcome. A source execution reaches the witness
reload if it continues that far. Earlier returns are possible in the model.
[Pinned outer loop](https://github.com/andrew-j-wade/metamath-turing-machines/blob/5d676aec074a94f598959cb3b7733a8f7781762f/zf2.nql#L400-L417)

Let `W = 35201709282492`. The scheduler reaches the cursor
`(prooflist = 1, nextproof = W - 3)` in the last command of candidate
`W - 4` when the return test is erased. The next five commands and their
effects on the proof stack are as follows.

| Candidate | Opcode and parameters | Stack effect |
| --- | --- | --- |
| `W - 4` | `(0, 0, 0, 0)` | Push the all-zero B1 instance. |
| `W - 3` | `(14, 4, 87, 1)` | Push the selected membership schema instance. |
| `W - 2` | `(15, 3, 88, 0)` | Replace that instance with its universal closure over variable 3. |
| `W - 2` | `(0, 0, 0, 0)` | Push a second all-zero B1 instance. |
| `W - 1` | `(16, 2, 89, 0)` | Pop the latter B1 and the universal formula, then push 0 because the major operand has universal tag 4. |

Lean checks the concrete cursor and command sequence. Under the listed
stack effects, `live_suffix` checks that the first B1 remains immediately
below the zero top at the witness reload. This holds for any prior stack
and any formula code pushed by opcode 14. The opcode-17 acceptance still
works there because `witness_hits_every_stack` shows that the numeric
matcher uses the candidate's operands. `return_by_witness` proves a
source-register body that returns on this command for every incoming
stack must return at some finite point on or before the witness reload.
It leaves open the first return point and the verification of the rest
of the source clauses.
[Source B1](https://github.com/andrew-j-wade/metamath-turing-machines/blob/5d676aec074a94f598959cb3b7733a8f7781762f/zf2.nql#L412-L417) ·
[Source B6a, GEN, and DET](https://github.com/andrew-j-wade/metamath-turing-machines/blob/5d676aec074a94f598959cb3b7733a8f7781762f/zf2.nql#L576-L606)

The successful source branch would replace the assembled code 12 with
1. With the pinned emitter's additive register assignment, the same
register values instead give 13. `additiveResult_ne_exit` proves the
general local obstruction. A match leaves the assembled implication
code plus the conclusion, which is at least 2. A mismatch leaves 0.
The witness therefore cannot be transported by a simulation of this
assignment as replacement. These statements are about the final arithmetic
branch, with the selector retaining its result. Actual tape reachability
still needs a verified register/tape simulation. The independent replay
regenerated the pinned fixture byte for byte and checked that the blank
run remained live through 100,000,000 physical transitions. That finite
observation does not settle whether some later transition enters `HALT`.
[Assignment dispatch](https://github.com/andrew-j-wade/metamath-turing-machines/blob/5d676aec074a94f598959cb3b7733a8f7781762f/nqlast.py#L440-L455) ·
[Additive transfer](https://github.com/andrew-j-wade/metamath-turing-machines/blob/5d676aec074a94f598959cb3b7733a8f7781762f/framework.py#L515-L530)

```sh
lake build --wfail +Silmaril.Computability.BusyBeaver.ZFC549.Outer.Examples
```

### Boundaries for subsequent work

The source-clause correspondence is proved for the numeric register
model. The preceding selectors supply the preserved incoming operand
stack and the counter at the clause boundary. Completing the checker
requires proofs of those prefix invariants, validation of the other
clauses against a stated calculus, and coverage of the outer candidate
enumeration. Any claim of refutations needs a corrected code-1
interpretation and a justification of the over-range behavior.

Table compilation requires a separate exact simulation. In particular the
pinned emitter's register-expression assignment path issues an additive
transfer without clearing the destination. Its use at
`topwff = param1` follows an implication construction that can leave
`topwff` nonzero. The source model uses replacement at that assignment.
A bridge needs to settle this at the register/tape boundary before
transporting any source outcome to the literal table. A standalone compiler
probe with `a = 1; b = 2; a = b; if (a == 3) { return; }` in `main` reaches
`HALT` in 4,337 tape steps with the pinned compiler. It exercises the
assignment behavior independently of the 549-state fixture.
[Register expression and assignment emission](https://github.com/andrew-j-wade/metamath-turing-machines/blob/5d676aec074a94f598959cb3b7733a8f7781762f/nqlast.py#L120-L127) ·
[Assignment dispatch](https://github.com/andrew-j-wade/metamath-turing-machines/blob/5d676aec074a94f598959cb3b7733a8f7781762f/nqlast.py#L440-L455) ·
[Additive transfer](https://github.com/andrew-j-wade/metamath-turing-machines/blob/5d676aec074a94f598959cb3b7733a8f7781762f/framework.py#L515-L530)

An end-to-end ZFC claim would also require proof transports between the
checked source calculus and a chosen scoped ZFC derivability predicate.
Silmaril’s set-theory syntax,
soundness and model theorems supply a target for that transport. The
Metamath text checker supplies an example of executable checker soundness.
Its existing set.mm common-fragment correspondence leaves the larger
predicate/equality transport as separate work.
[Scoped ZFC theorems](../../../Silmaril/Logic/SetTheory/Thms.lean) ·
[Metamath checker](../../../Silmaril/Logic/Metamath/Verify/Thms.lean) ·
[Common fragment](../logic/logic-arithmetic.md)

The Lean results concern table identity, bounded execution, and the
covered source checker. The full-table halting or nonhalting question
and its connection to ZFC consistency remain outside these proofs.

For an exact consistency witness, build a fresh searcher around a
decidable certificate format for a named ZFC presentation. Prove
acceptance gives a derivation of a fixed false sentence and that every
refutation has a certificate. Then prove fair enumeration on blank
input and preserve and reflect halt through a verified compiler or a
checked simulation of the exact output table. Wade's fixture can remain
a specimen for cross-checking historical constructions and those
simulation interfaces.
