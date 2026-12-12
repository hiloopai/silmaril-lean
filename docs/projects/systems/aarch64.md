# AArch64 user-mode integer core

A Lean model of a small part of AArch64, the 64-bit Arm architecture: Armv8.0 integer code
of user programs (exception level EL0), one thread, little-endian. It is written by hand from
the Arm A64 ISA XML and the Arm Architecture Reference Manual (Arm ARM), and makes no claim of
equivalence with Arm's ASL pseudocode, with sail-arm, or with real CPUs. Out of scope: SIMD,
floating point, EL1 and higher, system calls, atomics, weak memory, Armv8.1 and later.

## What is modelled

The state is the registers X0–X30, the stack pointer SP, the PC, the condition flags NZCV and
a byte memory made of areas with read, write and execute permissions. The 18 instructions:
ADD, ADDS, SUB, SUBS and ORR (shifted register); CSEL, CSINV; B.cond, CBZ, CBNZ, RET; MOVZ;
NOP; BRK; ADD (immediate); LDRB, LDR and STR (immediate offset: unsigned, pre-index and
post-index, the last two with writeback of the new address to the base register).
- An X register is 64 bits; a W register is its low 32 bits, and a W write clears bits 63:32.
- Register 31 is SP as the base of a load or store and in ADD (immediate); everywhere else it
  is the zero register, which reads as 0 and ignores writes.
- An alias decodes to the instruction it stands for: `cmp w0, w1` is SUBS into the zero register.

## Modules

Namespace `Silmaril.Machine.AArch64`, region `Machine`; headers in `Silmaril/Machine/AArch64/`,
longer proofs in `Silmaril/Proofs/Machine/AArch64/`.
- `Flags`, `State`, `Memory`, `Instr`, `Decode`: the parts above and the decoder.
- `Step`: one step, `MState.step`. `Rel`: the same semantics written as rules.
- `Litmus`: litmus tests, each one instruction showing one rule of the architecture.
- `Fixtures`: three compiled C functions (`sat_add_u32`, `clamp_i32`, `strlen`) up to RET.
- `Difftest`: the replay of the real-CPU tests below.

`Memory` builds on `Silmaril.Process.Memory`, the existing byte memory. This is an exception
to [`regions.toml`](../../../regions.toml): `Process` depends on `Machine`, not the other way round.

## One step and its outcomes

| Outcome of [`MState.step`](../../../Silmaril/Machine/AArch64/Step/Defs.lean) | Meaning |
|---|---|
| `retired next` | the instruction completed; `next` is the state after it |
| `trapped imm` | a BRK instruction with immediate `imm` |
| `fetchFault` | the PC is misaligned, or one of the 4 bytes there is not executable or not stored |
| `dataFault` | a load (LDRB, LDR) or a store (STR) failed |
| `unsupported word` | the model makes no claim about this step; `word` is the fetched word |

`unsupported` is **not** a claim that the CPU raises an Undefined Instruction exception
(SIGILL). A fault returns no next state: the model has no exception entry, and after a failed
load or store Arm can leave registers or memory UNKNOWN (R_TNVSL, Arm ARM D1.4.1.4, p. D1-7214).

## Rules

**Assumed**: settings the model takes as given; where one does not hold, the model is wrong.
Three are bits the operating system sets in system registers (E0E, A and TBI below).
- No stage 2 translation, no debug events, no interrupts, `PSTATE.IL = 0`.
- Little-endian data: `SCTLR_EL1.E0E = 0` (B2.9.3, p. B2-316; D24.2.174, p. D24-9706).
- Unaligned LDR and STR are performed: `SCTLR_EL1.A = 0`, Normal memory (B2.8.2.1.1, p. B2-312).
- Address tagging is off: all 64 bits of an address count (`TBI0 = TBI1 = 0`, D8.8, p. D8-7810).
- The read, write and execute bits of a memory area are taken as given (no page tables).

**No claim**: the step gives `unsupported` when
- the decoder gives `none`: for a reserved (UNDEFINED) word, any instruction outside the 18,
  a hint other than NOP, and a load or store with writeback whose base is also its data
  register (other than register 31), which Arm leaves open (CONSTRAINED UNPREDICTABLE); the
  header of [`Decode/Defs.lean`](../../../Silmaril/Machine/AArch64/Decode/Defs.lean) lists all;
- a word is fetched at PC `0xFFFF_FFFF_FFFF_FFFC`, where `PC + 4` would overflow and Arm
  says the PC "becomes UNKNOWN" (D7.2.1, p. D7-7640);
- a load or store has SP as base and SP is not a multiple of 16: whether it faults depends on
  `SCTLR_EL1.SA0` (D1.4.10.2, p. D1-7259).

**Chosen**: where Arm separates two cases, or allows more than one result, the model picks one.
- A misaligned PC and a failed fetch are both `fetchFault` (Arm: a PC alignment fault,
  D1.4.10.1, p. D1-7258, and an Instruction Abort, D1.4.5.6, pp. D1-7230 to D1-7231).
- A 4- or 8-byte access that would pass address `2^64` is `dataFault` (K1.2.9, p. K1-16818;
  from `load_eq_none_of_span_past_limit`, `store_eq_none_of_span_past_limit` and
  `Step.eq_dataFault_of_accessFails`).

## What is proved, and what is not

Each item is a kernel-checked Lean theorem with no `sorry`. The regression file checks that
the main ones (agreement, `returns`, litmus) use only the axioms `propext`, `Classical.choice`
and `Quot.sound` ([`Regression.lean`](../../../tests/semantics/aarch64/Regression.lean)).
- `ExecRel.iff_exec : ExecRel instr m o ↔ instr.exec m = o` (38 rules) and
  `Step.iff_step : Step m o ↔ m.step = o` (5 rules), in
  [`Rel/Thms.lean`](../../../Silmaril/Machine/AArch64/Rel/Thms.lean). The rules do not call
  `exec` or `step`, but share `fetch`, `decode` and small helpers with them and follow the
  same Arm pseudocode. So the agreement checks neither the decoder nor the helpers, cannot
  catch a misreading of Arm made in both, and says nothing about hardware.
- `addWithCarry_eq_spec` (32 bits), `addWithCarry_eq_spec_64`: the flags equal Arm's
  `AddWithCarry`, transcribed over whole numbers. `condHolds_eq_spec`: the 16 conditions
  equal Arm's table (C1.2.4, p. C1-350).
- Every word of the three functions decodes (`satAddU32_decodes`, …). `SatAddU32.returns`,
  `ClampI32.returns`, `Strlen.returns`: with the code at `0x1000` (for the first two, alone in
  memory) and the return address X30 outside it, each function runs to its RET from every
  register state (for `strlen`: every readable, zero-terminated string) and returns its
  specification, the C source transcribed by hand.
- 13 litmus records (5 named tests), each a theorem `…_passes`: one step from a fixed
  state gives the expected outcome (`w-zero-ext`: a W write clears bits 63:32).
- **Not proved**: there is no encoder, so there is no `decode (encode i) = some i`.

## Tested on a real CPU

A vector is one recorded line: a start state, and what the CPU did from it. The
[vectors](../../../data/aarch64/difftest/README.md) were recorded on an Apple M1 Pro in a Linux
VM on 2026-12-08. Lean replays each line and compares X0–X30, SP, PC, NZCV, the data memory
and the outcome. The verdicts are pinned by `#guard`, a check that runs during the build:
- 301 single-instruction cases: 273 agree, 26 give `unsupported` (counted apart, also where
  the CPU raised SIGILL), 2 differ with an explanation, 0 differ without one.
- 34 runs of whole functions: 30 return and 4 stop at a failed load in `strlen`; all agree.

These are tests of chosen inputs on one CPU, not proofs. The 2 differences come from address
tagging: Linux turns it on (`TCR_EL1.TBI0 = 1`, D24.2.193, p. D24-9917), so the CPU ignores
the top byte. In case `ret-tagged`, X30 = `0x0100000070000010`: the CPU branches to
`0x70000010`, the model to the full value. In `ldr-tagged` the CPU loads, the model faults.

To repeat the checks (first `make cache` if you can, see [development](../../development.md)):

```sh
make check-integrations-operational CHECK_TARGETS=+Silmaril.Machine.AArch64.Rel.Thms
bash tools/aarch64-difftest/check-vectors.sh
```

The first builds the AArch64 proof and replay modules with `--wfail` and runs the regression
and pinned-word checks; the second checks only the vectors. To record new vectors, see the
vectors README and the [harness](../../../tools/aarch64-difftest/README.md).

## Sources

| Source | Version | Used for |
|---|---|---|
| Arm A64 ISA XML | 2026-09 | the decoding and Operation of each instruction |
| Arm ARM (DDI 0487) | M.d | general rules: registers, faults, alignment |
| sail-arm | `329d500` | `Instr` fields, decode check; [no code](../../../NOTICES/sail-arm/) |
| AAPCS64 | 2026Q3 | registers of arguments, result and return address; C type sizes |
| gcc, binutils, qemu | 14.2.0, 2.44, 10.0.3 | the fixtures' words and the test harness |
