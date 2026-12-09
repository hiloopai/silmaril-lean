# Running RV64 and x86-64 programs on Maurer machines

The [RV64](../Silmaril/Sim/MaurerISA/RV64/Thms.lean) and
[x86-64](../Silmaril/Sim/MaurerISA/X64/Thms.lean) bridges expose Silmaril's
existing memory-backed instruction sets as [Maurer computers and
machines](maurer-machines.md). Both support decoded instruction lists and
execution from bytes at the current program counter.

## Run two instructions

These [examples](../Silmaril/Sim/MaurerISA/Examples/Defs.lean) compute 42.

| ISA | First instruction | Second instruction | Result | Bytes |
| --- | --- | --- | --- | --- |
| RV64 | `addi a0, zero, 40` | `addi a0, a0, 2` | x10 | 4 + 4 |
| x86-64 | `mov rax, 40` | `add rax, 2` | RAX | 7 + 7 |

The x86 instructions use the register forms with sign-extended 32-bit
immediates. Each example installs the ISA encoder's bytes at `0x1000` on
one readable, executable, non-writable page. The initial PC or RIP points
there. The example ends after two retirements. Neither word includes a halt.

From the repository root, run `lake build --wfail +Silmaril.Sim.MaurerISA.Examples.Thms`.
Save the following as `/tmp/MaurerDemo.lean` and run
`lake env lean /tmp/MaurerDemo.lean`.

```lean
module

import Silmaril.Sim.MaurerISA.Examples.Thms
meta import Silmaril.Sim.MaurerISA.Examples.Defs

open Silmaril.Sim.MaurerISA

-- Run the decoded RV64 word with only the base fragment enabled.
#eval ((RV64.isa.fragment RV64.base).run RV64.Example.word
  (store (.live RV64.Example.initial))).map RV64.Example.answer

-- Fetch both instructions from executable memory.
#eval RV64.Example.answer (RV64.isa.clocked.run [(), ()]
  (store (.live RV64.Example.initial)))
#eval X64.Example.answer ((X64.isa 0).clocked.run [(), ()]
  (store (.live X64.Example.initial)))

example : RV64.Example.answer (RV64.isa.clocked.run [(), ()]
    (store (.live RV64.Example.initial))) = some 42#64 :=
  RV64.Example.clocked

example (exit : Silmaril.X86.Word) :
    X64.Example.answer ((X64.isa exit).clocked.run [(), ()]
      (store (.live X64.Example.initial))) = some 42#64 :=
  X64.Example.clocked exit
```

The outputs are `some (some 42#64)`, `some 42#64` and `some 42#64`.
In the first result the outer `some` means the mask allowed the word.
The inner `some` means the final configuration is live and gives the register
value. The two `example` statements check the results as theorems.

## Choose what drives execution

Use `D := RV64.isa` or `D := X64.isa exit`. Start with
`store (.live s)` for an existing ISA machine state `s`.

* `D.decoded.run word` supplies the instructions in list order. The ISA
  updates registers, flags where applicable, data memory and PC/RIP. Even
  after a taken branch, the next instruction comes from the list.
* `D.clocked.run (List.replicate n ())` uses the ISA's own fetch, decode
  and execute step on every live tick. Fetch faults and undecodable bytes
  are possible. A stopped configuration stays stopped.
* `D.step_of_fetched` and `D.run_of_fetches` prove equality of the
  **entire Maurer memory** for matching executions. `D.Fetches` checks
  the current memory and PC/RIP at every live prefix, including the
  instruction that stops execution. RV64 requires four-byte alignment and
  the four encoded little-endian bytes. x86 requires the executable bytes
  of the canonical encoding at its encoded length. A branch or code write
  can invalidate the premise. The [example proofs](../Silmaril/Sim/MaurerISA/Examples/Thms.lean)
  discharge it for both installed images.

Read the result with `read`. A retirement produces `.live next`. Any
other outcome produces `.halt before outcome`, retaining the pre-state
and all outcome fields. On RV64, EBREAK gives `.stopped`. On x86, UD2
gives `.trapped`, and RET to `exit` gives `.returned final` with the
post-pop state. Divide faults and conditions depending on undefined flags
remain distinct outcomes. The `exit` parameter has no effect on the example.

The two `run_clocked` theorems project to the existing retirement-only
`Machine.Execution.run` via `Config.live?`. That projection forgets the
reason for stopping. `Bridge.reaches_halt` preserves the reason and gives
an equivalence with a finite prefix of retirements followed by the specified
terminal outcome. `RV64.stops_iff` and `X64.returns_iff` specialize it to
the native `Stops` and `Returns` predicates.

## Prove a block once and enlarge the model

1. Write a list of `Silmaril.RiscV.Instr` or `Silmaril.X86.Instr`. Map it
   with `RiscV.Ext.Instr.ofBase` or `X86.Ext.ofInstr` respectively.
2. Use `base_step` or `base_run` from the corresponding bridge. The
   executable machine `D.fragment base` returns exactly the existing
   `Machine.Block.run` register state paired with the original memory.
3. Use `decoded_base_run` to get the same result in the full local decoded
   model. For a postcondition, use [strict WP](projects/maurer-wp.md).
   Each `Example.refined` proves the register result for **any** partial
   model preserving the fragment's defined steps, for arbitrary incoming
   registers and memory. `Example.decoded` applies this to the unmasked
   model. `Example.clocked` then uses the concrete fetch proof.

The [mask laws](../Silmaril/Sim/MaurerISA/Fragment/Thms.lean) apply to
any Boolean instruction predicate. `fragment_eq_mask` identifies the
executable mask with `MaurerUB.Machine.mask` on `D.indexed`. Indexing by
instruction keeps names independently selectable even when their effects
coincide. `fragment_run_iff` says the result is defined exactly when all
letters are enabled, including any suffix after a stop. A disabled letter
causes `none` (UB). An enabled fault or stop gives `some` with a terminal
configuration and a false reply. A false reply alone cannot identify the fault.

## When does a singleton request retain an alias?

Import [`Silmaril.Sim.MaurerISA.Aliases.Thms`](../Silmaril/Sim/MaurerISA/Aliases/Thms.lean).
Fix a decoded action `a` and an admissible memory `v`. The request is one
execution of `[a]` from `v` with the exact decoded successor. The two
[least tables](../Silmaril/Sim/MaurerISA/Aliases/Defs.lean) minimize below
different references:

| Table | Which action `b` stays defined at `v`? |
| --- | --- |
| `Bridge.indexedLeast` | Only `a`: the instruction itself indexes the operation. |
| `Bridge.decodedLeast` | Any `b` selecting the same extensional operation in the embedded total machine: its step must agree with `a` on **every** admissible memory. |

`RV64.Aliases.regression` distinguishes `ADDI x0,x0,0` from `ADDIW x0,x0,0`.
They decode to different actions. On every live configuration they discard
the write and advance PC by four; on every terminal configuration they both
preserve the stop. Requesting only ADDI retains ADDIW in `decodedLeast` but
makes it UB in `indexedLeast`. Both tables reproduce the **entire successor
memory** and the same one-element reply list for ADDI. Each retained alias
also reads the same post-step bit in this ISA bridge.

Both minima require the **entire input memory** to equal `v`, including its
incoming bit; changing only that bit is enough for UB. Conversely, agreement
at a single input does not identify operations: ADDI and EBREAK agree at a
stopped input but disagree on a live one. The [closed checks](../Silmaril/Sim/MaurerISA/Aliases/Checks.lean)
cover both boundaries and distinguish a defined false reply from UB.

## Memory and scope

The [shared representation](../Silmaril/Sim/MaurerISA/Defs.lean) has two
Maurer addresses. Address `false` holds the whole configuration, including
the existing [process memory](../Silmaril/Process/Memory.lean) with its
regions, permissions and backing bytes. Address `true` holds a Boolean.
Both bits are admissible independently of the configuration, so splicing
memories preserves their types. Finite variability follows from the two
addresses. `store` and every step set the bit to “still live.”

The [representation laws](../Silmaril/Sim/MaurerISA/Thms.lean) include
`pack_read_bit`, `reply_eq`, `read_run` and `run_store`.
`computer_run_store` gives the four-tuple result on the word of extensional
operations selected by the six-tuple. This encoding supports exact state
recovery. Its Maurer regions cannot distinguish individual registers or bytes.

The reference semantics are the local [RV64 machine](../Silmaril/Raw/Machine/RiscV/Ext/Machine.lean)
and [x86-64 machine](../Silmaril/X86/Ext/Machine.lean).
RV64 directly uses `Instr.exec`. x86 uses [`Ext.exec`](../Silmaril/X86/Ext/Semantics.lean)
and classifies its result as in `Ext.step`, justified by `step_of_fetch`.
These are sequential user-mode models. Their instruction coverage, memory
checks and feature assumptions carry over. The proofs establish no hardware,
Sail, privileged trap-handler or concurrent execution correspondence.

## Verify

```sh
make check CHECK_TARGETS='+Silmaril.Sim.MaurerISA.Audits +Silmaril.Sim.MaurerISA.Aliases.Checks'
lake env leanchecker --fresh Silmaril.Sim.MaurerISA.Audits
```

The [audit](../Silmaril/Sim/MaurerISA/Audits.lean) checks the encoded
bytes, runs the examples and exercises stops, faults and disabled instructions.
It checks transitive axioms against the repository's three standard axioms.
