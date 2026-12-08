# What the varint replay establishes

For this [preserved SQLite lift](../fixtures/PROVENANCE.md), Lean BNIL, compiled
Sail and interpreted VeIR agreed on **37 cases at each of three lift tiers**.
Each comparison included the order of memory accesses. Why check order when
we can already compare every byte of final memory?

## Try the scratch swap

Choose ordinary input **1,056,767** (`0x101fff`, zero-based case 7). Its three
seven-bit groups are `40 3f 7f`. The encoder starts with the least significant
group, temporarily setting the high bit on each scratch byte. Swap just the
first two entries of a copy of its 15-event trace.

| Event | Recorded encode store, width 1 | After the swap |
| --- | --- | --- |
| 0 | `0x3ff6 ← ff` | `0x3ff7 ← bf` |
| 1 | `0x3ff7 ← bf` | `0x3ff6 ← ff` |

The addresses differ and no read intervenes. After both writes, memory is
identical. The encoder writes `c0` to the next scratch byte, clears the high
bit of `ff` and copies the bytes in reverse order. Both records give **`c0 bf 7f`**,
`put = get = len = 3`, decoded `1056767`, identical bounds and the same final
27-byte snapshot. The codec contract still passes. The [ordered comparator](../replay.py#L133-L147)
rejects event 0, expecting `[0,1,16374,1,255]` and seeing `[0,1,16375,1,191]`.

[Capture](capture.py) checks this counterexample on every run. The swap is a
deliberate edit of a recorded trace. All three engines produced the original.

## From the lift to the display

1. [Replay](../replay.sh) hashes the ELF and Binary Ninja export. The
   [importer](../Import.lean#L349-L375) reads the JSON at LLIL, MLIL SSA and
   HLIL SSA. The ELF establishes provenance. This test neither re-lifts nor
   executes the x86 binary.
2. [The harness](../Varint.lean#L80-L113) runs encode, decode and measure in
   order with fresh memory per case. There are 34 public-entry inputs and
   three repeated inputs that enter `putVarint64` directly. [Main](../Main.lean#L26-L49)
   emits Lean observations in `reference.json`, one `model.sail` per tier and
   one numbered MLIR file per case and tier.
3. [The replay comparator](../replay.py) parses native Sail CSV and VeIR i64
   results. It checks normal completion, all three returns, decoded word,
   encoded bytes, write counts and bounds, coverage, scratch range and every
   ordered event. An independent format calculation checks the bytes and
   lengths. Capture repeats the comparisons from the raw files, checks every
   load against earlier stores and compares both full snapshots with memory
   reconstructed from the trace. The five [negative checks](../replay.py#L149-L170)
   also reject a changed decoded word, byte count or write bound, and reordered
   or dropped scratch events.
4. [The JSON](evidence.json) keeps **one agreeing trace per case**. Per tier,
   218 buffer stores + 218 buffer loads + 260 scratch accesses + 37 result
   stores = **733 events**. Measure returns a count and makes no memory access.
   The totals count each case and tier once across the engines, giving
   **111 trials and 2,199 events**. No encoder write escaped its allowed regions.

This is finite differential evidence. The engines share an importer and an
observation model. Agreement here cannot establish a general simulation theorem
or the lift's fidelity to the ISA. The trace covers explicit codec accesses,
excluding instruction fetches, implicit return-address pops and backend bookkeeping.

## Read the two source excerpts together

Both excerpts come verbatim from the LLIL emission, with one-based inclusive
line numbers. They implement a [BNIL store](../../../Silmaril/Machine/BNIL/Defs.lean#L338-L343).

| Emitted source | Where to look |
| --- | --- |
| `llil/model.sail` 77–81 | [Sail emitter](../../../Silmaril/Machine/BNIL/Sail.lean#L209-L217). Shift the chosen byte down, truncate to eight bits, call `set_byte` with the initialization flag and emit one event after the loop. |
| `llil/7.mlir` 1938–1943 | [VeIR emitter](../../../Silmaril/Machine/BNIL/VeIR.lean#L310-L350). In `^putByte`, `llvm.lshr` and `llvm.trunc` select the byte. The first store writes it. The second marks it initialized (`%k4 = 1 : i8`). The loop exits to `^event` once per logical access. |

For input `0x0102030405060708`, the final decoder store places
`08 07 06 05 04 03 02 01` at `0x2000` in little-endian order. Eight iterations
give **one** event of width 8. The encoded buffer at `0x1000` holds the nine
varint bytes `80 c0 c0 b0 a0 94 8c 87 08`.

## Embed and inspect offline

Embed the JSON at assembly time, escaping `<` as `\u003c` inside a JSON script
element. The page can then read its text without a server, network or toolchain.
Key cases by `(input, direct)`. Keep `input`, `decoded` and event `value` as
decimal strings, using `BigInt` for arithmetic. The raw event tuple is
`[phase, op, addr, width, value]`. Capture maps phases 0/1/2 to
`encode`/`decode`/`measure` and operations 0/1 to `load`/`store`.
Widths count bytes. The [synthetic addresses](../Varint.lean#L57-L59)
cover the buffer `[0x1000, 0x1009)`, result `[0x2000, 0x2008)` and scratch
`[0x3ff6, 0x4000)`. Events are in execution order. The `bytes` array is in
address order.

- At `128` the encoder stores `00` at `0x1001` before `81` at `0x1000`.
- At `2^63 − 1` and `2^63`, `put/get/len` changes from `9/9/9` to `9/9/10`.
  JavaScript `Number` rounds these two inputs to the same value.

## Reproduce or check

The [source revision](https://github.com/hiloopai/silmaril-lean/tree/664599157576a7cd8c31532e7db0887a80ebad07)
uses Lean `nightly-2026-11-05`. This capture used the [Sail 0.20.0 Linux release](https://github.com/rems-project/sail/releases/tag/0.20-linux-binary)
with its Z3 4.13.0, GCC 14.2.0, Python 3.13.5 and
[VeIR at e1680c0](https://github.com/opencompl/veir/tree/e1680c0413286d7d85b54c48359bd498d6b6bbf1)
built with Lean `v4.37.0-rc1`. See the [prerequisites and bootstrap options](../README.md).

From the repository root, each of these commands runs a fresh replay.

```sh
python3 -B tools/bnil-varint/demo/capture.py --check   # compare every byte
python3 -B tools/bnil-varint/demo/capture.py           # atomically regenerate
```

To retain the sources and raw outputs, run the following in a shell with the
tools installed. Add `--bootstrap` to `replay.sh` for the documented Nix setup.

```sh
set -eu
runs=$(mktemp -d)
BNIL_ARTIFACT_DIR="$runs" ./tools/bnil-varint/replay.sh
python3 -B tools/bnil-varint/demo/capture.py --artifacts "$runs"/bnil-varint.* --check
```

With `--artifacts`, Python 3.10+ alone can recheck a retained run or regenerate
by omitting `--check`. This mode validates file contents. Only a fresh run
checks process success. Capture pins two SHA-256 manifests, each hashed over
sorted `sha256sum` lines with relative paths. One covers the replay sources,
toolchain pin and fixtures. The other covers the reference, 114 generated
backend sources and 114 raw stdout files, including unused VeIR trace slots.
Timings, logs and host binaries are excluded. A missing or changed input stops
generation before any write. For an intentional pin change, review the source
diff, run a fresh replay, inspect the new records and excerpt locations, then
update the corresponding manifest hashes in [capture.py](capture.py).

The SHA-256 of `evidence.json` is
`d8051ba432a73fb18e7c3b7ac1caecfa917dbe76f6e56811ac84e95a1fc1b5bf`.
