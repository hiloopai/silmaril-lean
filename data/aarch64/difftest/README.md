# AArch64 native differential vectors

What a real arm64 CPU did with 301 single A64 instructions, and with the three fixture
functions run whole, each from a chosen start state, by the harness in
`tools/aarch64-difftest/` (its README has the case, run and vector formats and the result
rules). Lean replays every line: the cases against the model's `step` in
`Silmaril.Machine.AArch64.Difftest`, the runs against `step` repeated until the function
returns or stops in `Silmaril.Machine.AArch64.Difftest.Runs`. The files are evidence for
tests, not proofs, and introduce no Lean axiom.

| File | Origin | SHA-256 |
| --- | --- | --- |
| `fixtures.native.txt` | the harness run natively once with `--runs`, unedited: 34 runs of `tools/aarch64-difftest/runs.txt` | `36c29d6f140b84de7f1ce87844178673b5195a240e5d16ca7bf576592a4f53a5` |
| `vectors.native.txt` | the harness run natively once, unedited: 301 cases of `tools/aarch64-difftest/cases.txt` | `175edf37e1b0fe134919fd2651542e487491a2b8f3dc1f2c6e4873d5f20f6eb2` |

## The run

Both files come from one harness binary, run twice in the same session: once for the cases,
once with `--runs`. The 301 case lines are byte-identical to those of the previous recording
(harness sha256 `253ca9455412580cc4fbbb79c1e3570c86f3e308f51f8a45ea32ab5a152806e4`); only
the header's sha256 lines of `driver.c`, `gen.py` and the harness changed.

Recorded on 2026-12-08. The machine, macOS, VM and `dmesg` rows are as reported by the
person who ran it; the kernel, page size and `MIDR_EL1` are in the files' headers.

| | |
| --- | --- |
| Machine | Apple M1 Pro, macOS 27.2.1 |
| Linux VM | Colima 0.10.3 (Docker runtime, aarch64, 2 CPUs, 2 GiB) |
| Kernel | `Linux 6.8.0-117-generic #117-Ubuntu SMP PREEMPT_DYNAMIC` aarch64, 4 KiB pages; all CPUs started at EL1 (`dmesg`), so EL0 runs in the EL1&0 regime |
| Container | `debian:trixie-slim`, `--platform linux/arm64` |
| `MIDR_EL1` | `0x00000000610f0000`: implementer `0x61` (Apple), part number 0, the value the hypervisor gives the VM |
| Harness | sha256 `ea7439f2858c36b51c3ae693c7570ac6e8032792dc3c93705e48525add539c08`, static, built by `run.sh build` with the pinned corpus toolchain (gcc 14.2.0, binutils 2.44, glibc 2.41) |

Each file's header records the toolchain, the sha256 of the sources it was made from
(`cases.txt`, `driver.c` and `gen.py` for the cases; `runs.txt`,
`fixtures/pinned/words.txt`, `driver.c` and `gen.py` for the runs) and of the harness, the
kernel, the CPU, the page size, the layout and the start-up self-check (`ok`).

## Repeating it

From the repository root, with Docker and the corpus toolchain image
(`corpus/toolchain/image.sh`):

```sh
bash tools/aarch64-difftest/run.sh build OUTDIR      # OUTDIR/harness, the sha256 above
```

Copy `OUTDIR/harness` and `tools/aarch64-difftest/native.sh` to an arm64 Linux machine,
make both executable (`chmod +x`; a copy may drop the bit), and run there, for example in a
container on an Apple-silicon Mac:

```sh
docker run --rm --platform linux/arm64 -v "$PWD:/w" -w /w debian:trixie-slim \
  sh native.sh ./harness > vectors.native.txt
docker run --rm --platform linux/arm64 -v "$PWD:/w" -w /w debian:trixie-slim \
  sh native.sh ./harness --runs > fixtures.native.txt
```

Then, back in the repository:

```sh
bash tools/aarch64-difftest/run.sh check-smoke vectors.native.txt    # ok 301 cases
bash tools/aarch64-difftest/run.sh check-smoke fixtures.native.txt   # ok 34 runs
```

New files replace these together with `SHA256SUMS` (two lines, as
`sha256sum fixtures.native.txt vectors.native.txt` prints them, with the paths from the
repository root) and the `rawSha256` pins: in
`Silmaril/Machine/AArch64/Difftest/Defs.lean` for the cases, with the expected verdicts
there and the header pins in its `Checks.lean`; in
`Silmaril/Machine/AArch64/Difftest/Runs/Defs.lean` for the runs, with `explainedRuns` there.

## Checks

```sh
bash tools/aarch64-difftest/check-vectors.sh                       # sha256s, the headers' source pins
lake build --wfail +Silmaril.Machine.AArch64.Difftest.Checks       # the replay of the cases
lake build --wfail +Silmaril.Machine.AArch64.Difftest.Runs.Checks  # the replay of the runs
```

`make check` runs all three (the AArch64 line of `check-integrations-operational`). Lake does
not rebuild a module when a file it reads with `include_str` changes: `check-vectors.sh` makes
the `rawSha256` pins follow the files, so a new file forces its replay to run again.
`check-vectors.sh` fails when a source no longer has the sha256 a file's header records: the
file then no longer describes the harness in the tree.

## Results of the runs

The replay's guard asks for, and the native file gives:

| Verdict | Runs |
| --- | --- |
| agree | 34 |
| no claim (Lean stops with `unsupported`) | 0 |
| differ | 0 |
| harness rule broken | 0 |
| `expect` line of `runs.txt` not held | 0 |

| Fixture | Runs | Result |
| --- | --- | --- |
| `sat_add_u32` | 8 | returned: X0 and NZCV as `expect` says |
| `clamp_i32` | 12 | returned: X0 and NZCV as `expect` says |
| `strlen` | 10 | returned: X0 as `expect` says, NZCV unchanged |
| `strlen` | 4 (`strlen-fault-*`) | SIGSEGV at the LDRB, EC `0x24`, `addr=` the byte it reads |

A `returned` run agrees when Lean's run reaches the start X30 with the same X0–X30, SP, PC,
NZCV and memory. A `fault` run agrees when Lean's run stops with `dataFault` at the same PC,
with the same registers except those the LDRB writes (its target, and the base it writes
back), the same memory, and `addr=` the address the LDRB reads, computed from the A64 ISA
XML's Operation section, not by the model.

What the runs do not show: they are one CPU and chosen inputs. Through `strlen` one cannot
see whether LDRB zero-extends or sign-extends a byte: every loaded byte is only tested
against zero (`strlen-high-bytes` has bytes from `0x80` only as "not zero"), and no loaded
byte stays in a compared register. W1's byte is overwritten by `mov x1, x0`; W2 ends as the
terminating 0 in a returned run, and in a fault run W2 is the faulting LDRB's target, which
is not compared. Nor can one see whether CBZ tests W or X: the upper bits of W1 are always
zero after LDRB, or a post-index LDRB: `strlen` has none. The single-instruction cases cover
the first and the last (the `ldrb-*` cases load bytes from `0xc0`, and `ldrb-post`). The
fixtures run at `0x70000000`, not at the theorems' `0x1000`.

## Results of the cases

| Verdict | Lines |
| --- | --- |
| agree | 273 |
| no claim (the model says `unsupported`) | 26 |
| differ, explained | 2 |
| differ, not explained | 0 |
| harness rule broken | 0 |

The 26 lines with no claim: 14 SIGILL (`udf`, `hlt`, `movz-w-hw2`, the seven `rsv-*`
encodings, `bc-cond`, and the three writeback-overlap cases `ldrb-wb-overlap`,
`ldr-wb-overlap`, `str-wb-overlap`); 5 SP alignment faults (the `*-sp-misaligned` cases);
7 words the CPU runs and the model does not decode (`simd-add`, `adds-imm`, `nm-movk`,
`nm-and`, `nm-ldur`, `nm-br`, `litmus-outcome-sep-unsupported`). `unsupported` is never
counted as agreeing with SIGILL.

The two explained differences are the top byte of an address. Linux runs EL0 with
`TCR_EL1.TBI0 = 1` (Arm ARM DDI 0487 M.d, D24.2.193, p. D24-9917), so the CPU ignores the
top eight bits of a data address and of a branch target (D8.8, p. D8-7810;
`AArch64_BranchAddr` and `AddrTop` in the A64 ISA XML 2026-09 shared pseudocode). The model
assumes address tagging off.

| Line | CPU | Model |
| --- | --- | --- |
| `ret-tagged` (X30 = `0x0100000070000010`) | branches to `0x70000010` | PC = `0x0100000070000010` |
| `ldr-tagged` (X0 = `0x0100000070010000`) | loads from `d0` | `dataFault` (no page at the tagged address) |

## What the native lines are consistent with

| Setting | Lines |
| --- | --- |
| `SCTLR_EL1.A = 0`: an unaligned access is performed (B2.8.2.1.1, p. B2-312) | `ldr-unaligned`, `str-unaligned` and the offset 1, 3, 7 cases retire |
| `SCTLR_EL1.SA0 = 1`: SP alignment checking at EL0 (D1.4.10.2, p. D1-7259) | the `*-sp-misaligned` cases give SIGBUS with ESR EC `0x26` |
| `TCR_EL1.TBI0 = 1`: top byte ignored | `ret-tagged`, `ldr-tagged` |

Every SIGSEGV and SIGBUS line carries an ESR whose EC (D24.2.44, pp. D24-8641 to D24-8645)
matches the harness's `fetch=` field: `0x20` or `0x22` with `fetch=bad`, `0x24` or `0x26`
with `fetch=ok`. SIGTRAP and SIGILL lines carry no ESR record.

## Compared with `qemu-aarch64` 10.0.3

The same harness under qemu-user differs from this CPU on 9 lines, all of them lines where
the model makes no claim:

* the five misaligned-SP cases retire: qemu-user does not check SP alignment;
* the three writeback-overlap cases retire. They are CONSTRAINED UNPREDICTABLE (Arm ARM
  K1.2.17.11.1 for LDRB and K1.2.17.10.1 for LDR, p. K1-16824; K1.2.17.24.1 for STR,
  p. K1-16829); the SIGILL on this CPU is consistent with the UNDEFINED option;
* `bc-cond` retires: qemu implements FEAT_HBC; the SIGILL here is consistent with a CPU
  without it.

qemu gives no ESR record.
