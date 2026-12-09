# VeIR replay of SQLite varint length

[VeIR](https://github.com/opencompl/veir/tree/4888294eb0bd4acba85ba530f57408b356160f05)
([license](https://github.com/opencompl/veir/blob/4888294eb0bd4acba85ba530f57408b356160f05/LICENSE))
uses Lean `v4.35.0-rc4`. Install elan, Git, Bash, Python 3.10+, `pkg-config`
and GMP development headers. The first run fetches VeIR, its pinned Lake
dependencies and the Lean toolchains. The build stays under
`${XDG_CACHE_HOME:-$HOME/.cache}/ghidra-varint`. To use an existing clean
checkout at the same commit, set `VEIR_DIR`. The script writes the driver,
proof sources and a temporary Lake configuration in that checkout's `.lake`.

Run from the repository root.

```sh
set -eu
cd tools/ghidra-varint/backends
dir=$(mktemp -d)
lake build --wfail +Silmaril.Machine.Ghidra.Backends.Defs
lake env lean -DwarningAsError=true --run Cases.lean "$dir"
for suite in length shift branch alias; do
    veir/run.sh "$dir/$suite.json" "$dir/$suite.veir.jsonl"
    cmp "$dir/$suite.expected.jsonl" "$dir/$suite.veir.jsonl"
done
python3 -B veir/emit.py "$dir/length.json" > "$dir/length.mlir"
```

## Execution

[emit.py](emit.py) maps each instruction to a block in one `func.func`.
Register writes produce SSA values. Low EAX writes preserve the upper half
of RAX. `arith` operations and `llvm.intr.ctpop` compute flags as well as
data. `cf.br`, `cf.cond_br` and `func.return` forward the full register vector.
VeIR requires the first block to have no predecessors.

[Replay.lean](Replay.lean) invokes VeIR's parser with verification enabled and
unregistered dialects disabled. It pairs PCs with parsed blocks in source
order. [Runner.lean](Runner.lean) calls the upstream
[block interpreter](https://github.com/opencompl/veir/blob/4888294eb0bd4acba85ba530f57408b356160f05/Veir/Interpreter/Basic.lean)
once per unit of fuel and follows the actual successor pointers. Each trace
row records the PC just executed and the outgoing arguments or return values.
Exhaustion keeps the prefix. Poison in an observed register, undefined behavior
and interpreter failures abort replay. Removing a terminator must produce a
specific verifier diagnostic.

## Proof boundary

The reference for replay is the raw p-code trace. In this adapter,
`run_sound` relates two VeIR execution procedures. Neither that theorem
nor agreement with the p-code trace establishes
[ISA soundness](../README.md#isa-soundness) relative to independent Sail
x86 execution with immutable code and separate, mutable data.

[Sound.lean](Sound.lean) builds separately from the executable with warnings
fatal and checks the axioms of all four theorems.

- `run_sound` proves that any successful bounded replay gives the same
  entire final interpreter state and results as VeIR's `interpretBlockCFG`.
- `shift_eq` proves that the guarded shift in VeIR's
  [typed integer semantics](https://github.com/opencompl/veir/blob/4888294eb0bd4acba85ba530f57408b356160f05/Veir/Data/LLVM/Int/Basic.lean)
  agrees with raw `INT_RIGHT` and avoids even intermediate poison.
  The shifted word must have positive width representable in the count type.
- `run_of_blocks` and `length_of_blocks` require `BlocksAgree`, a valid
  entry pointer and an initial invariant. Agreement means each successful
  instruction under the invariant matches a VeIR block's outgoing registers,
  successor or return, and preserves memory and the invariant across edges.
  The length theorem uses the raw 32-instruction bound for 64-bit inputs.

The [length certificate](Length/README.md) proves `BlocksAgree` for the
original graph, derives entry validity and proves the full trace and
all-input count in the upstream interpreter. Run its separate check from
the repository root.

```sh
./tools/ghidra-varint/backends/veir/Length/check.py --fresh
```

The kernel checks the reified graph. The connection from MLIR bytes to
the inspected context is checked during execution. VeIR's
[parser](https://github.com/opencompl/veir/blob/4888294eb0bd4acba85ba530f57408b356160f05/Veir/Parser/MlirParser.lean)
uses partial definitions opaque to kernel reduction. Verification checks IR
structure and types. The external comparisons test the emitter, parsed SSA
operands, branch destinations, argument order and native execution on the
listed inputs. Only the length profile is lowered. Its validated return
packet abstracts stack linkage, and its data memory is untouched.
The runner threads VeIR's memory across edges. A profile with data accesses
would also need a memory relation and observations for read/write events.
