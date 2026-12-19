# AArch64 differential harness

Untrusted tooling for the differential check of the AArch64 model
(`Silmaril/Machine/AArch64`): run single A64 instructions on a real arm64 CPU, or on
`qemu-aarch64`, from a chosen start state, and record what happened as a *vector file*:
X0–X30, SP, PC, NZCV, the changed memory bytes, and whether the instruction retired,
faulted or hung. The same harness also runs the three fixture functions (`sat_add_u32`,
`clamp_i32`, `strlen`) whole, from their first word until they return or fault, and records
those *runs* in a second file. The native vectors in `data/aarch64/difftest/` are replayed in
Lean against the model's `step` (`Silmaril/Machine/AArch64/Difftest`), `check-vectors.sh`
checks their sha256 and the sources their header pins, and `make check` runs both. The
library imports nothing from here; it reads `cases.txt` for the ids, and `runs.txt` for the ids and the `expect` lines.

| File | Role |
|---|---|
| `cases.txt` | the cases: one instruction each, with its start state |
| `runs.txt` | the runs: one fixture function each, with its start state and expected result |
| `fixtures/pinned/words.txt` | the fixture words (gcc 14.2.0, binutils 2.44), read by `gen.py` |
| `driver.c` | the static harness: runs every case (or run) in a forked child, prints the vectors |
| `gen.py` | `build` (check cases and runs, assemble the cases, compile) and `check-smoke` |
| `run.sh` | Docker wrapper: `build`, `qemu [--runs]`, `check-smoke` |
| `native.sh` | runs a built harness natively on an arm64 Linux machine |
| `check-vectors.sh` | the native vectors' sha256, and their header's pins of these sources |

## Running

Everything that builds runs in the corpus toolchain image
`silmaril-corpus-toolchain:trixie-20251103` (built by `corpus/toolchain/image.sh`, never
pulled), with no network and these sources mounted read-only:

```
bash tools/aarch64-difftest/run.sh qemu > vectors.qemu.txt         # build, run under qemu
bash tools/aarch64-difftest/run.sh qemu --runs > fixtures.qemu.txt # the same, the runs
bash tools/aarch64-difftest/run.sh check-smoke vectors.qemu.txt    # prints ok <n> cases
bash tools/aarch64-difftest/run.sh check-smoke fixtures.qemu.txt   # prints ok <n> runs
bash tools/aarch64-difftest/run.sh build OUTDIR                    # OUTDIR/harness and .sha256
```

`check-smoke` tells the two kinds of file apart by their `# format:` line (`1` for cases,
`runs-1` for runs) and checks a case file against `cases.txt`, a run file against `runs.txt`
and the fixture listing.

The harness is a static arm64 Linux binary, and the same sources give the same bytes. On an
arm64 Linux machine, copy `harness` and `native.sh` there, make both executable (a copy may
drop the bit), and run them. On an Apple-silicon Mac, in a container of the Colima VM:

```
docker run --rm --platform linux/arm64 -v "$PWD:/w" -w /w debian:trixie-slim \
  sh native.sh ./harness > vectors.native.txt
docker run --rm --platform linux/arm64 -v "$PWD:/w" -w /w debian:trixie-slim \
  sh native.sh ./harness --runs > fixtures.native.txt
```

`native.sh HARNESS [--runs]` passes the binary's sha256, `--oracle native` and `--runs`
when given; the harness itself is `harness [--runs] --oracle <string> --harness-sha256
<64 hex>`. The qemu run is a smoke test of the tool; the native run is the oracle.

## Case format (`cases.txt`)

A case is a block from `case <id>` to `end`; `#` lines are comments. For example:

```
case ldr-unaligned
  asm ldr x1, [x0]
  word f9400001
  x0 @d0+0x1
  page d0 rw- c0c1c2c3c4c5c6c7c8c9cacbcccdcecf
  expect retired
end
```

`asm` is one instruction (or `.inst 0x…` for a word the assembler cannot name) and `word`
its encoding; `gen.py build` assembles every `asm` with `aarch64-linux-gnu-as
-march=armv8-a` and fails if the word differs or the assembler prints anything (unless the
case says `allow-warning`). Optional lines: `pc`, `x0`…`x30`, `sp` (a value is hex, decimal
or `@<page>±0x<hex>`), `nzcv` (four bits N Z C V), `code` (the code page's permissions:
`r-x`, `r--`, `---`), `page <d0..d3> <---|r--|rw-> [<hex>]`, `expect`, `tagged`. The header
of `cases.txt` lists them. Every value is chosen by hand; there is no random stream.

`gen.py` also rejects, unless the case is `tagged`, a start PC outside the window below
(`fetch=` is read from the layout, known only there) and a RET, BR or BLR whose target
register holds an address outside the window; and always a BLR whose target is the start PC
(it would run twice and change X30 in between), and a start SP on the signal stack
`[0x71000000, 0x71010000]`. An instruction that moves SP onto the signal stack is not
supported.

Fixed layout, the same on every machine: the code page at `0x70000000`, the data pages `d0`
to `d3` at `0x70010000`, `0x70020000`, `0x70030000`, `0x70040000`, each 64 KiB (so 4K, 16K
and 64K page kernels all work). The code page holds the case word at offset 0 and the stop
word `brk #0xd1ff` (`d43a3fe0`) everywhere else; a data page holds the listed bytes, then
zeros. The window `[0x6ff00000, 0x70100000)` holds these pages and nothing else (checked
for every case). Registers not named are `0x003c3c3c00000000 + n` (in a run, X30 is
`@code+0x100`); SP is `0x70080000` (16-aligned, not mapped); NZCV is `0000`.

## Vector file format

Header lines (`# key: value`): format, compiler, assembler and libc with their Debian
package versions, the build command, the sha256 of `cases.txt`, `driver.c`, `gen.py` and
the harness, the oracle (the qemu version, or `native`), kernel, CPU (`midr_el1`, or
`unknown`), page size, layout, the self-check result and the number of cases. Then one line
per case, in the order of `cases.txt`:

```
<id> in word=<8> pc=<16> sp=<16> nzcv=<1> x0=<16> … x30=<16> code=<perm> pages=<list> out <result>
```

with all hex lower-case and fixed width, and `<result>` one of

```
retired stop=<SIG> pc=<16> sp=<16> nzcv=<1> x0=<16> … x30=<16> mem=<changes>
fault <SIG> code=<si_code> addr=<16> esr=<16|none> fetch=<ok|bad> pc=<16> sp=<16> nzcv=<1>
      x0=<16> … x30=<16> mem=<changes>        (one line)
timeout pc=<16>
```

`mem=` lists every byte of every mapped data page that differs from its initial value, as
`<address>:<byte>` in address order, or `-`. A child that dies without a line gives
`<id> crash status=<hex>`, a setup failure `<id> error <what>`, and an unexpected stop
`… out error unexpected-stop <SIG> pc=<16>`. `check-smoke` rejects all three.

Before any case the harness checks itself: for each of the 16 NZCV values, flags written
through the signal frame are what `mrs x0, nzcv` reads (the register: C5.2.11, p. C5-998;
reading it at EL0: p. C5-999); a `nop` with
every default changes only the PC, by 4; a store to a read-only page gives SIGSEGV with
`SEGV_ACCERR` at the store address. If one fails, the file ends with
`# self-check: FAILED <what>` and no case lines.

## The result rule

A child maps the pages, sends itself SIGUSR1, and the handler writes the start state into
the signal frame (X0–X30, SP, PC, and NZCV in PSTATE bits 31:28); returning from the handler
runs the instruction. The first SIGTRAP, SIGSEGV, SIGBUS, SIGILL or SIGALRM (2 s) ends it:

* **retired**: the signal came at a PC other than the start PC, and either it is SIGTRAP at
  a 4-aligned PC in the code page that holds the stop word, or it is SIGSEGV or SIGBUS with
  `si_addr` = PC and the PC misaligned or inside the window (the fetch after a branch out of
  the code page faulted). The registers are the state after the instruction.
* **fault**: the signal came at the start PC: the instruction itself trapped or faulted (for
  a BRK, "The preferred return address is the address of the breakpoint instruction, not the
  next instruction", D2.7.3.2, p. D2-7295). `fetch=bad` means that, from the
  layout alone, the start PC is not 4-aligned or not in the executable code page; `esr=` is
  the frame's ESR record when the kernel gives one.
* **timeout**: SIGALRM; the instruction never reached a stop. A branch to the start PC runs
  the instruction again, which is why `b-self` (`b.eq .` taken) and `ret-self` (`ret` with
  X30 = the start PC) are `timeout`.
* anything else is an `error unexpected-stop` line, never `retired`.

## What the Lean model is expected to say

| Harness line | Lean `step` (the Lean replay) |
|---|---|
| `retired` | `retired`, with the same state |
| `fault SIGTRAP` at a BRK | `trapped imm`, the immediate of the word |
| `fault`, `fetch=bad` (SIGSEGV or SIGBUS) | `fetchFault` |
| `fault SIGSEGV`, `fetch=ok` | `dataFault` |
| `fault SIGBUS` at an SP-based access with SP not 16-aligned | `unsupported` (no claim) |
| `fault SIGILL` | `unsupported` (no claim) |
| `timeout` | `retired` with PC = the start PC and nothing else changed |

Lean `unsupported` is never counted as SIGILL: the model leaves out many words that a CPU
runs (SIMD, ADDS immediate, …), and their lines say `retired`.

## Run format (`runs.txt`)

A run is a block from `run <id>` to `end`, in the style of `cases.txt`. For example:

```
run strlen-cross-pages
  fixture strlen
  x0 @d0+0xfffc
  page d0 rw- @fffc 61626364
  page d1 rw- 656600
  expect returned x0=0000000000000006
end
```

`fixture <name>` names a function of `fixtures/pinned/words.txt`; `gen.py` reads its words
from there (they are never typed again). The optional lines are `x0`…`x30`, `sp`, `nzcv` as
for a case, and `page <d0..d3> <perm> [@<off>] [<hex>]`: the listed bytes (at most 256)
start at offset `<off>` of the page, 1 to 4 lower-case hex digits, default 0; the rest of the
page is zero. There is no `asm`, `word`, `pc`, `code`, `allow-warning` or `tagged` line: the
PC is always `0x70000000`, where the fixture's words start, and the code page is always
`r-x`, with the stop word everywhere after the words. The defaults are those of a case,
except **X30, the return address, which is `@code+0x100`**: a stop word after the words of
every fixture. Every run has an `expect` line:

```
expect returned x0=<16 hex> [nzcv=<1 hex>]
expect fault <SIGSEGV|SIGBUS|SIGILL|SIGTRAP> pc=<16 hex> addr=<16 hex>
```

`gen.py` rejects a run whose fixture is not in the listing, whose start X30 is not 4-aligned,
in the code page and after the fixture's words (so the word there is a stop word), or whose
start SP is on the signal stack, and an offset with no listed bytes or listed bytes past the
end of the page.

## Run vector file format

The header has the first line `# AArch64 fixture run vectors. Generated by
tools/aarch64-difftest; do not edit.` and the keys format (`runs-1`), compiler, assembler,
libc, build, `sha256 runs.txt`, `sha256 fixtures/pinned/words.txt`, `sha256 driver.c`,
`sha256 gen.py`, `sha256 harness`, oracle, kernel, cpu, page-size, layout (as for cases, with
`words-at 0` in place of `word-at 0`), self-check (the same checks run first) and runs. Then
one line per run, in the order of `runs.txt`:

```
<id> in fixture=<name> words=<8>,<8>,… pc=<16> sp=<16> nzcv=<1> x0=<16> … x30=<16> code=r-x
     pages=<list> out <result>                                                   (one line)
```

A page is `d<i>:<perm>:<hex>`, or `d<i>:<perm>@<off>:<hex>` with a 4-digit offset when it is
not 0. `<result>` is one of

```
returned stop=SIGTRAP pc=<16> sp=<16> nzcv=<1> x0=<16> … x30=<16> mem=<changes>
fault <SIG> code=<si_code> addr=<16> esr=<16|none> fetch=ok pc=<16> sp=<16> nzcv=<1>
      x0=<16> … x30=<16> mem=<changes>        (one line)
timeout pc=<16>
```

with `mem=`, `crash` and `error` lines as for cases.

## The run result rule

The child starts the run as it starts a case, at `0x70000000`. The first SIGTRAP, SIGSEGV,
SIGBUS, SIGILL or SIGALRM (2 s) ends it:

* **returned**: SIGTRAP at a PC equal to the start X30, which holds a stop word: the
  fixture's RET went there.
* **fault**: the signal came at a 4-aligned PC inside `[0x70000000, 0x70000000 + 4·n)` for
  a fixture of n words: that instruction trapped or faulted ("For synchronous exceptions
  other than exception generating instructions, the preferred exception return address is
  the address of the instruction that generates the exception", R_QYCWH, D1.4.1.5,
  p. D1-7216; for a BRK, D2.7.3.2 as above). `addr=` is `si_addr`, which Linux takes from
  FAR_EL1, the "Faulting Virtual Address" of a Data Abort (D24.2.47, from p. D24-8852). The
  code is `r-x`, so the fetch of a fixture word never faults (`fetch=ok`).
* **timeout**: SIGALRM.
* anything else, including a stop word other than the start X30 and a fetch fault outside
  the fixture's words, is an `error unexpected-stop` line; a run never "retires".

`check-smoke` fails on a `timeout`, `error` or `crash` line, on a `returned` line whose PC is
not the start X30, on a `fault` line whose PC is not one of the fixture's words, and unless
the line holds the run's `expect` (x0 and nzcv if given; the fault's signal, pc and addr).
Unlike a case, a fault line's registers are not checked against the start state: the
instructions before the faulting one ran.

## Linux settings relied on

* `SCTLR_EL1.A = 0`: "An unaligned access is performed" (B2.8.2.1.1, p. B2-312;
  D24.2.174, p. D24-9717). The unaligned cases test it.
* `SCTLR_EL1.SA0 = 1`: a load or store at EL0 with SP as the base and SP not 16-aligned
  raises an SP alignment fault (p. D24-9716); Linux sends SIGBUS.
* `TCR_EL1.TBI0 = 1`: "Top Byte ignored" (D24.2.193, p. D24-9917). The default registers
  have bits 63:55 clear, so this never changes a branch target except in the `tagged` cases.

## Known differences

* qemu-user does not check SP alignment: `ldr-sp-misaligned` and the like retire under qemu
  and give SIGBUS on a CPU (`expect qemu:retired native:SIGBUS`).
* qemu gives no ESR record (`esr=none`, also on the fault runs); a native run gives the ESR,
  and its EC tells a fetch (0x20, 0x22) from a data fault (0x24) and an SP alignment fault
  (0x26).
* `ldr-tagged` and `ret-tagged`: the CPU ignores the top byte (TBI0), the model does not
  (it says `dataFault`, or a tagged PC).
* SIMD and the other words the model leaves `unsupported` run on a CPU.
* `str-cross-ro` stores 8 bytes across a writable and a read-only page and faults: the bytes
  it may have written are UNKNOWN (D1.4.1.4, p. D1-7214), so they are recorded and nothing is
  claimed. Which byte's address the fault reports is not fixed either (D24.2.47, p. D24-8853).
* The writeback-overlap cases (`ldrb-wb-overlap` and others) are CONSTRAINED UNPREDICTABLE;
  their lines record one choice.
* There is no case for the last word of the address space: it cannot be mapped.

## What is not compared

The SIMD&FP registers, PSTATE bits other than NZCV, `si_code` (qemu and Linux differ, for
example `ILL_ILLOPN` and `ILL_ILLOPC`), the bytes of the code page, and the register state
of a `timeout`. Memory outside the data pages is not compared: a store to an address in no
data page of the case leaves no trace in `mem=`. A `fault` line records the registers, but the
model claims nothing about the state after a fault.

## Notes for the Lean replay

A well-formed Lean memory for a case needs every byte of every mapped 64 KiB page backed:
the code page with the case word at offset 0 and the stop word everywhere else, each data
page with its listed bytes and then zeros. For a run, the code page holds the fixture's words
from offset 0, and a data page its listed bytes at their offset, zeros elsewhere.
`Litmus.regions` uses a 4-byte code region and must not be reused as is.

## Credits

The ideas of a test SP swapped in for one instruction, fixed addresses, a forked child per
check and the `mrs nzcv` self-check come from arm64-hol (`SequentAI/arm64-hol` at
`763526283cc5184852479605b2915d6fe382f205`, BSD 3-Clause); no code was taken from it.
