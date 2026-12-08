# Can you erase a write?

Run this from the repository root with the [pinned Lean toolchain](../../../lean-toolchain).

```sh
./tools/bnil-varint/demo/lean.sh
```

The [runner](lean.sh) uses the [isolated Lake package](../lakefile.toml)
and treats warnings as errors. It needs no Mathlib build, Python, Nix or target tools.

SQLite encodes **128** as `81 00` in hex. The high bit of `81` says another
byte follows. Its remaining seven bits give 1, so the two bytes decode to
`1 × 128 + 0 = 128`. Take just the first byte, **0x81 = 129**, into a
[separate BNIL program](Demo.lean#L19-L25). We introduce the duplicate write
here. This says nothing about how often the varint encoder writes that byte.

```text
writes    return    [0x1000]    ordered memory events
   2        129       0x81      W(0x81) → W(0x81) → R(0x81)
   1        129       0x81                W(0x81) → R(0x81)
   0        trap — uninitialized byte at 4096 (0x1000)
```

Read the first two rows from the right. Both end in the same write and read.
The return and the entire one-byte snapshot agree. **Only the trace remembers
the first write.** If a translation dropped that write, a checker comparing
just returns and final bytes would accept it. Checking ordered events catches
the omission.

Erase the remaining write and the read fails. An in-bounds byte can still
be unwritten. Even writing zero would initialize it.

## What Lean checks

[`oneMoreWrite`](Demo.lean#L43-L69) proves all three outcomes for **every**
`UInt8` using the real [BNIL interpreter](../../../Silmaril/Machine/BNIL/Defs.lean#L315).
Each run starts fresh with one byte at `0x1000` and four steps of fuel. The
[read-back lemma](../../../Silmaril/Machine/BNIL/Thms.lean#L21) works for any
prior memory, so it applies after either final write. The interpreter also
appends each event. The proof fixes the full ordered sequence, including tag
0, operation, address, width 1 and value. The error case returns only a message.

The command prints the theorem's axioms, then executes and checks the three
cases for `0x81`. To follow the same programs into the generated source, open
`tools/bnil-varint/.lake/build/byte-demo/`. Each filename starts with its write count.

- In `2.sail`, find `function bnil_0`. Compare the two `mem_store` calls before
  `mem_load` with the single store in `1.sail`. [Sail emission](../../../Silmaril/Machine/BNIL/Sail.lean#L74)
- In `2.mlir`, find the three branches to `[^access]`. The fifth operands are
  `%k5`, `%k5`, `%k6`. The constants at the top give 1, 1, 0 for write, write,
  read. In `1.mlir` there are two such branches.
  [VeIR emission](../../../Silmaril/Machine/BNIL/VeIR.lean#L194)

Only BNIL runs here. The theorem makes no claim about target execution or
general projection soundness. The [full replay](../README.md) compares actual
backend executions on a finite varint corpus.
