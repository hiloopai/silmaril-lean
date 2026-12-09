# Sail replay of the raw codec packets

[The emitter](emit_codec.py) translates all 194 IMARKs of the admitted
graph to Sail functions. Each function performs its assignments and memory
accesses in packet order and returns a successor, a return, or the first
fault. The [memory operations](memory.sail) check spans with unbounded
integers. They use one validity bit per backing byte and a little-endian
payload. Each load or store records one event, including repeated loads
and eight-byte stores.

[The driver](observe.sail) initializes the arguments, checks the layout
before consuming fuel and follows the emitted control flow. Each completed
IMARK contributes its PC, all 13 post-step registers and the cumulative
event count. On success the driver prints the ABI return value, base,
backing bytes and chronological events. On failure it prints the first
diagnostic and the completed trace prefix. The caller never observes the
partial memory of a failed call.

## Reproduce

Use Linux x86-64 or AArch64, the [repository Lean toolchain](../../../../../lean-toolchain),
Bash, Python 3.10+, curl, Git, tar, sha256sum, a C compiler and the GMP
and zlib development packages. [The installer](../../sail/toolchain.sh)
verifies the [Sail 0.20.3 archive](https://github.com/rems-project/sail/releases/tag/0.20.3-binary)
([source](https://github.com/rems-project/sail/tree/60695b1ea377048f0adc39c62671cd099b2ed9f6))
on each invocation. Downloads go under `${XDG_CACHE_HOME:-$HOME/.cache}/ghidra-varint`.

From the repository root, generate the original program and inspect
`model.sail` and `driver.sail` in `$d/codec`.

```sh
cd tools/ghidra-varint/backends/codec
d=$(mktemp -d)
lake build --wfail +Silmaril.Machine.Ghidra.Backends.Codec.Defs +Silmaril.Machine.Ghidra.Varint.Codec.Trials
lake env lean -DwarningAsError=true --run Cases.lean "$d"
mkdir "$d/codec"
sail/run.sh "$d/codec.json" "$d/codec.sail.jsonl" "$d/codec"
sail/prove.sh "$d/codec"
```

The [combined check](../README.md) compares each field with the Lean
observations, runs the edited graph and exchanges actual caller states
between backends.

## Kernel checks

[The proof script](prove.sh) runs `sail --lean` on the same saved source
compiled by `sail -c`. Sail generates legacy Lean imports. In a temporary
project the script adds a compatible import header to [the proof
declarations](Check.lean.in) and uses a pinned
[lean-sail](https://github.com/rems-project/lean-sail/tree/e4745c82fe329f162700020dcd31da6b342473b9).
No library module imports that project.

- `layout_eq` and `region_eq` compare the generated layout and span tests
  to the raw interpreter. The span result includes the tag or bounds
  diagnostic, assuming matching backing base and length and RSP ≥ 10.
- `scratch_reads` and `scratch_fault` use the generated dispatcher at
  PC 59 with a valid layout and matching stack pointer. An accessible,
  initialized byte in nonnegative packed memory leads to PC 64. Its high
  bit is cleared and five events extend the prefix in order. An absent or
  uninitialized byte produces the corresponding first fault.
- `wide_store` checks that the generated word store either reports bounds
  or writes one 64-bit slice, marks eight bytes initialized and adds one event.

The script audits these five theorems and requires a Sail type error for
a widened load result. The checks do not establish full codec equivalence.
Other packets, the driver, serialization, Sail translation, C compilation
and runtime execution remain outside this proof. Return linkage follows the
[raw codec abstraction](../../../codec/README.md).
