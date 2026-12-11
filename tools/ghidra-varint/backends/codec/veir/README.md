# VeIR replay of the SQLite varint codec

[VeIR](https://github.com/opencompl/veir/tree/4888294eb0bd4acba85ba530f57408b356160f05)
([license](https://github.com/opencompl/veir/blob/4888294eb0bd4acba85ba530f57408b356160f05/LICENSE))
pins Lean `v4.35.0-rc4`. On Linux, install elan, Git, Bash, Python 3.10+,
`pkg-config` and GMP development headers. The first build downloads the
toolchains, VeIR and its pinned Lake dependencies. The checkout lives under
`${XDG_CACHE_HOME:-$HOME/.cache}/ghidra-varint`. Set `VEIR_DIR` to reuse a
clean checkout at the same commit. [run.sh](run.sh) writes build files only
under that checkout's `.lake` directory.

Run the original and edited graphs from the repository root. The two
`program.mlir` files remain in the printed directory for inspection.

```sh
set -eu
cd tools/ghidra-varint/backends/codec
dir=$(mktemp -d)
lake build --wfail +Silmaril.Machine.Ghidra.Backends.Codec.Defs +Silmaril.Machine.Ghidra.Varint.Codec.Trials
lake env lean -DwarningAsError=true --run Cases.lean "$dir"
for suite in codec mutations; do
    mkdir "$dir/$suite"
    veir/run.sh "$dir/$suite.json" "$dir/$suite.veir.jsonl" "$dir/$suite"
    cmp "$dir/$suite.expected.jsonl" "$dir/$suite.veir.jsonl"
done
echo "$dir"
```

## Target execution

[emit.py](emit.py) emits one `func.func`. Its entry checks the layout before
dispatching to put, helper or get. The function entry has no predecessors,
so the branch from PC 207 to PC 0 remains an ordinary edge. All 194
instructions receive the full register vector. Extra blocks check accesses,
pass event tuples and return the first diagnostic. The ordinary return path
projects AL or EAX according to the selected entry.

Each access checks both the backing array and the permitted region with
65-bit exclusive endpoints. After the check, the graph uses the offset from
the caller's base to address two [VeIR memory objects](https://github.com/opencompl/veir/blob/4888294eb0bd4acba85ba530f57408b356160f05/Veir/Interpreter/Memory.lean).
One holds the bytes, the other their initialization flags. An absent byte
begins as poison. The graph checks its flag before `llvm.load`. An
`llvm.store` updates data and a parallel store sets the corresponding flags.
An eight-byte result is stored little-endian with alignment 1. One dedicated
edge carries the kind, region, address, size and value of each successful
raw access, including repeated scratch reads.

[CodecReplay.lean](CodecReplay.lean) verifies the parsed function, identifies
the 13-argument instruction blocks in source order, and appends the
five-argument event records to the caller's prefix. On success it reads
back every caller byte, checking that initialization flags agree with native
poison bits. A source fault reports the diagnostic and the completed trace.
VeIR errors or observed poison abort the test. Deleting the first layout
guard terminator must produce the upstream verifier's terminator diagnostic.

## Fuel and proofs

[CodecRunner.lean](CodecRunner.lean) follows actual VeIR successor pointers.
Each instruction, including its checks, consumes one unit of caller fuel.
A separate bound of `(fuel + 1) * (blockCount + 1)` limits target steps.
Reaching it is an interpreter failure. For the original 260-block graph,
dispatch takes at most three blocks. PC 59 is the longest packet with 15
blocks for four loads and one store. Exhaustion inspects one more entry.
Counting the emitted blocks gives an upper bound of `4 + 15 * fuel` steps.

[CodecSound.lean](CodecSound.lean) proves that bounded returns agree with
VeIR's [CFG and function interpreters](https://github.com/opencompl/veir/blob/4888294eb0bd4acba85ba530f57408b356160f05/Veir/Interpreter/Basic.lean),
including final memory. The function theorem starts with fresh variables
at the first block of a one-region function. On exhaustion the history
contains exactly the charged marker entries plus the next, unexecuted one.
[Span.lean](Span.lean) proves agreement of typed VeIR integer expressions
with the source layout and whole-access checks on representable arguments.
Both proof files check their axioms and stay outside the executable.

These proofs do not certify the emitted SSA operands and edges, the event
and memory representation, the target step estimate, or the native run.
The comparisons test those connections on the supplied cases. Stack linkage
remains abstract at the validated return packet.
