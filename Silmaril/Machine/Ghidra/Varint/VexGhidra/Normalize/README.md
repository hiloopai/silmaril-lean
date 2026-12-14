# Common-end CFG normalization

Import `Silmaril.Machine.Ghidra.Varint.VexGhidra.Normalize.Thms`.
The executable entry point in `Normalize.Defs` is
`normalize : List Vex.Raw.Block → Option (List Vex.Raw.Block)`.

## Source and projection

[angr 9.2.179, CFGBase.normalize and _normalize_core](https://github.com/angr/angr/blob/9c7d92bfc48adc0a40e05b9de2129428939472e8/angr/analyses/cfg/cfg_base.py#L1137-L1406)
groups ordinary nodes by exclusive byte end and callstack key. The SHA-256 of
the entire source file is
`01d170eae8cc29cd27a8b1b29a260008e5123585d37fee5c3a39cf7864da1745`.
The greatest start in a group identifies the retained suffix. Longer nodes
become prefixes ending there, with boring edges to the suffix. New equal-end
prefixes can require further splits. This transforms the recovered CFG.
LibVEX IRSB optimization instead rewrites lifted IR within the lifting pipeline.
Neither that optimizer nor Function.normalize is modeled here.

We project the common-end rule onto a single AMD64 address space and context.
Contiguous IMarks supply sizes. Starts must be unique, overlaps must share
an end, and each interior start must coincide with a mark. Each round processes
all groups. The length of the input bounds the number of rounds attempted.
Final checks require valid, disjoint spans and stationary pivots.
`shape`, `disjoint` and `idempotent` prove properties of every accepted
result. There is no theorem of acceptance for every admissible input.

Incoming PC references keep their destinations. Prefix statements before the
cut remain intact, including early exits. A constant next PC implements the
new edge. Outgoing suffix behavior comes from the existing shorter IRSB.
This executable adaptation is specific to this interpreter. angr manipulates
graph edges and metadata, including successor migration, without slicing
IRSB statements. The model excludes conflicting successor sets, SimProcedures,
ARM address handling, jump tables, graph metadata and the upstream fallback
for unequal-end overlaps. It does not establish equivalence to Python or
validate instruction bytes, re-lifting, or SQLite artifacts.

## Execution contract

For each round, `Compatible` requires that every original lookup and block
step agrees with either one destination step or two connected destination
steps, for all guests and caller states at a fixed mode and layout.
`Certified` collects these local proof obligations. Structural acceptance
does not discharge them. A suffix can read a lost temporary, observe a
changed RIP, or have different validation or exit behavior.

`simulate` matches any original fuel f with some fuel between f and 2f.
`preservation` composes this through normalization with conservative upper
bound 2^length × f. Equality covers the entire result of `Vex.execute`,
including faults and exhaustion. This is forward simulation with adjustable
fuel. It makes no fixed-budget or intermediate-trace claim.

[Checks](../../../../../Proofs/Machine/Ghidra/Varint/VexGhidra/Normalize/Checks.lean)
proves a certificate for a prefix followed by a checked RET, for every mode
and layout. One original step succeeds, one normalized step exhausts, and
two succeed. Dropping the explicit RIP update makes the returned guests
differ whenever the incoming RIP differs from the cut. Structural tests
include three nested starts in unsorted order, empty input, duplicate starts,
a mid-instruction cut, unequal ends and a zero-length mark.

## Executable sufficient conditions

Run `normalize bs` for the structural checks and `checkRounds bs.length bs`
for the semantic checks. Both are pure syntax checks. `checkedRound` and
`checked` derive the local and iterated certificates for every mode and
layout. `checked_result_iff` combines the checks without a step agreement
premise. For each exact result other than exhaustion, some original fuel
produces it iff some normalized fuel produces it. This includes the final
guest and caller state or the exact fault. `result_iff` also works with a
manually proved certificate. The reverse direction uses persistence of
non-exhausted results under increasing fuel and the forward lower bound.

The checker compares first-match lookups at all addresses in either list.
Unchanged blocks need no restrictions. For a changed block it checks exact
syntax equality against three boring blocks with the same type environment,
standard RIP offset and bounded constant destinations. The original body
must consist of the prefix followed by the retained suffix verbatim.
The prefix permits arbitrarily many marks and non-RIP guest writes with
arbitrary expressions, then an explicit 64-bit RIP write to the cut.
It cannot bind temporaries. Thus both executions reach the suffix with
identical guest and caller state and an empty temporary environment, or
encounter the same prefix fault. Suffix statements may bind and use
temporaries, exit early or fault. The syntax check does not guarantee
that execution succeeds.

`acceptsRound` proves acceptance for this family with the changed block
and suffix first and arbitrary unchanged continuation. The checks include
a write of 42 to RAX, a suffix copying RAX via a temporary into RCX, and
an unchanged RET. The original succeeds in two steps and the normalized
program needs three. Negative tests remove the RIP write or introduce a
prefix temporary. The checker is conservative. Changed RET blocks,
prefix temporary bindings even when dead, and differently lifted suffixes
need separate certificates.

## Replay

Run from the repository root with the pinned lean-toolchain on PATH.
The checks print the public theorem and example axiom dependencies.

```sh
set -eu
export LEAN_PATH=$(mktemp -d)
d=Silmaril/Machine/Ghidra/Varint
v=$d/VexGhidra
p=Silmaril/Proofs/Machine/Ghidra/Varint/VexGhidra/Normalize
for f in $d/Codec/Memory $d/Codec/PCode $v/Vex $v/Normalize/Defs \
         $v/Normalize/Syntax $p/Core $p/Syntax $v/Normalize/Thms $p/Checks; do
  mkdir -p "$LEAN_PATH/$(dirname "$f")"
  lean -DwarningAsError=true -o "$LEAN_PATH/$f.olean" "$f.lean"
done
leanchecker --fresh Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.Normalize.Checks
```
