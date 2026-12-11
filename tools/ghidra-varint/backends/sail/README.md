# Executing the length graph in Sail

[The emitter](emit.py) writes one function per IMARK and a dispatcher over
the original PCs. Each temporary write binds a fresh local. Register fields
are fixed-width bitvectors, with partial writes preserving the high bits.
Shift counts are tested at their original width. The separate Sail driver
follows the emitted edges and prints the PC and all seven post-step registers
after each IMARK, including return. It takes only the graph and inputs.

## Replay and inspect

Use Linux x86-64 or AArch64 with Bash, Python 3.10+, curl, Git, tar, sha256sum,
a C compiler, the GMP and zlib development packages, and the
[repository Lean toolchain](../../../../lean-toolchain). From the repository
root, these commands leave the generated Sail sources and traces in `$d`.

```sh
set -eu
cd tools/ghidra-varint/backends
d=$(mktemp -d)
lake build --wfail +Silmaril.Machine.Ghidra.Backends.Defs
lake env lean -DwarningAsError=true --run Cases.lean "$d"
for suite in length shift branch alias; do
    mkdir "$d/$suite"
    sail/run.sh "$d/$suite.json" "$d/$suite.sail.jsonl" "$d/$suite"
done
sail/prove.sh "$d/length/model.sail" "$d/shift/model.sail"
```

Inspect `model.sail` for the step function and `driver.sail` for the trace
loop. See the [combined check](../README.md) for automatic comparisons on
all programs.

[The release installer](toolchain.sh) verifies the SHA-256 of the
[Sail 0.20.3 archive](https://github.com/rems-project/sail/releases/tag/0.20.3-binary)
([source](https://github.com/rems-project/sail/tree/60695b1ea377048f0adc39c62671cd099b2ed9f6))
on every run. It includes Z3, the prelude and the C runtime. The proof uses
a clean [lean-sail checkout](https://github.com/rems-project/lean-sail/tree/e4745c82fe329f162700020dcd31da6b342473b9)
compatible with the repository's Lean version. Downloads go under
`${XDG_CACHE_HOME:-$HOME/.cache}/ghidra-varint`.

## Proof scope

[The proof script](prove.sh) runs `sail --lean` on the same `model.sail`
used by `sail -c`. The upstream output uses legacy Lean imports. The script
adds an import header to the declaration fragments inside the temporary
generated project so they can refer directly to its unmodified dispatcher.
No library module imports this project.

In [Check](Check.lean.in), `steps` preserves RDI, RAX, ZF and the successor
or return at all ten PCs. `simulated` compares the raw interpreter with
Lean recursion over that dispatcher for every starting natural PC and fuel.
RDI, RAX and ZF must agree initially. Errors agree, including exhaustion
and invalid PC. `sail_finished` gives termination at entry with at least
32 steps, RDI zero and full RAX equal to the group count.

The script demands a Sail type error when RDI is narrowed to eight bits.
The optional second input checks a [kernel counterexample](Shift.lean.in)
at PC 19 where the edited shift leaves RDI zero instead of one. Both Lean files
audit theorem axioms. The proof inherits the raw fixture's return-linkage
abstraction. Equivalence of the other flags, the trace driver, Sail's
translations, C compilation and runtime behavior are outside the proof.
