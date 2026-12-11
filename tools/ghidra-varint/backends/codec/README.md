# Ghidra p-code for SQLite put and get in Sail and VeIR

Run the [SQLite 3.50.4 codec fixture](../../codec/README.md) through both
backends, then pass the bytes and event history from each backend's writes
to the other backend's reader. All three entries share one image.
Public put starts at PC 192, its helper at PC 0 and get at PC 272.
The jump from PC 207 to PC 0 stays in the graph.

## Reproduce

With [the repository Lean toolchain](../../../../lean-toolchain), Python
3.10+ and `sha256sum`, the following command checks the snapshot, builds
the proofs and runs the Lean comparisons without fetching packages.

```sh
./tools/ghidra-varint/backends/codec/check.py --lean-only
```

For the external runs, use Linux with elan, Git, Bash, curl, GNU coreutils,
tar, a C toolchain, pkg-config and the GMP and zlib development packages.
The first run fetches the pinned public tools. Use a new output directory
or omit `--out` for a temporary one.

```sh
./tools/ghidra-varint/backends/codec/check.py --out /tmp/ghidra-codec
```

[**Sail**](sail/README.md) compiles the emitted graph to C and generates
a Lean model from the same Sail file. [**VeIR**](veir/README.md) parses
and verifies the emitted function and executes its SSA instructions,
branches, LLVM loads and stores. See those guides for independent commands,
pins and proof assumptions. The [local Lake project](lakefile.toml) builds
the required public Silmaril modules. The root library target is
`lake build --wfail +Silmaril.Machine.Ghidra.Backends.Codec.Checks`.
External replay is opt-in. No root dependencies change.

## Admission and execution

[Lowering](../../../../Silmaril/Machine/Ghidra/Backends/Codec/Defs.lean)
calls [the public codec decoder](../../../../Silmaril/Machine/Ghidra/Varint/Codec/Decode.lean)
before inspecting caller state. It retains all 194 packets, including
padding. The 1,994 operations yield 1,955 ordered body operations, 14
conditional and 7 direct branches, and 6 complete return packets of 3
operations each. Each implicit fallthrough becomes an explicit jump.
Only return linkage is abstracted. The bodies include 14 byte loads
and 10 stores. A wide store emits one event.

The [CFG and trace loop](../../../../Silmaril/Machine/Ghidra/Backends/CFG.lean),
[Sail scalar emitter](../sail/emit.py), [VeIR builder](../veir/emit.py) and
[Sail archive pin](../sail/toolchain.sh) are shared with the length backends.
Codec-specific operations include sign extension, signed borrow, left shift
and Boolean tests on whole bytes. Ordered memory operations access the
caller's buffer, result and scratch regions. A successful PC 59 step
**loads the first scratch byte, stores its low seven bits, then reads
the new value three times** for SF, ZF and PF. All five events are visible.

[Cases.lean](Cases.lean) writes the input graph separately from observations
of the raw interpreter. It checks those observations against the lowered
model, public invocations and applicable [independent expectations](../../../../Silmaril/Machine/Ghidra/Varint/Codec/Expected.lean).
[The input reader](codec_program.py) checks a SHA-256 digest of the serialized
register layout and blocks for each profile. The external harness accepts
64-bit addresses and inputs, up to 80 backing cells, and an event prefix.
An uninitialized cell is encoded as 256. The Lean theorems impose no such
backing-size limit.

## Inspect the results

In the output directory, `codec.json` holds the original graph and test
cases. `codec/` contains the Sail model, driver and MLIR. Line numbers in
`codec.{expected,sail,veir}.jsonl` correspond to cases in input order.
The other suites use the same naming scheme. Both cross-backend runs use
`roundtrip.expected.jsonl` as the reference.

| Suite per backend | Calls | Completed IMARKs | First faults |
| --- | ---: | ---: | ---: |
| Original, all three entries | 149 | 8,683 | 25 |
| Structurally valid edited graph | 4 | 165 | 0 |
| Get on the other backend's 40 public puts and 41 helper calls | 81 | 3,520 | 0 |

The [checker](check.py) requires all 181 reachable marker PCs and all 189
edges to occur in the original traces. A row contains the executed PC,
13 post-step register values in the order specified by `regs`, and the
cumulative event count. Fuel counts IMARKs, including return. On success
the comparison also covers the return value, base, every initialized or
uninitialized cell and all ordered events, including the caller's prefix.
On error only the first fault is returned. The completed trace is diagnostic.

Tests include all size boundaries, bit 63, the maximum word, nonminimal
encodings, a buffer and a result ending at 2⁶⁴, and tight fuel bounds.
Faults cover 10 out-of-bounds accesses, 3 uninitialized loads, 8 invalid
layouts and 4 exhausted runs. The cross-backend inputs come from actual
successful outputs. Both readers must recover the count and all eight
little-endian result bytes.

### Sensitivity checks

Exact admission rejects each of three edits individually and together.
The separate `lowerEdits` path requires structural validation and emits one
test image containing all three. The probes isolate their effects.

- Removing the three flag loads at PC 59 preserves the bytes and return.
  The new events match the [guarded projection](../../../../Silmaril/Machine/Ghidra/Varint/Codec/Trials.lean)
  of the original. Only this mutation comparison uses projection.
- Changing the one-byte store at PC 248 writes zero for input 42.
- Masking the ninth byte at PC 516 changes the low byte of the
  decoded maximum word from 255 to 127.

Sail must reject a widened load result. VeIR must reject a missing
terminator. [Lean checks](../../../../Silmaril/Machine/Ghidra/Backends/Codec/Checks.lean)
also require specific diagnostics for malformed packets and callers.

## Proof boundary

- [Silmaril](../../../../Silmaril/Machine/Ghidra/Backends/Codec/Thms.lean)
  proves exact admission and agreement of the full trace, result and first
  fault for every entry, layout, input, caller and fuel. The lowered model
  uses [fixed-width scalar semantics](../../../../Silmaril/Machine/Ghidra/Backends/Codec/Scalar/Thms.lean)
  and the source's register and memory contracts. A separate theorem
  specifies the entire successful PC 59 state update.
- [Sail-generated Lean](sail/Check.lean.in) checks layout, regions, wide
  stores, and PC 59's success and fault paths against the actual generated
  functions.
- [VeIR](veir/CodecSound.lean) proves that bounded returns agree with its
  CFG and function interpreters, including final memory. [Guard proofs](veir/Span.lean)
  connect its typed 65-bit span checks to the codec layout and regions.

The proof checks audit transitive axioms against `propext`, `Classical.choice`
and `Quot.sound`. Neither external graph has an all-input equivalence proof.
The runs exercise emission, memory representation, trace collection and
external toolchains on the listed inputs. The shared proof preserves the
raw interpreter's behavior at the supplied fuel. It assumes valid caller
linkage and does not establish termination, wire-format correctness for
all inputs, compilation correctness or fidelity of SLEIGH translation.
