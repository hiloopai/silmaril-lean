# Bounded loops in the eBPF VM

[Defs](../../../Silmaril/Machine/BPF/LoopBridge/Defs.lean) and
[Thms](../../../Silmaril/Machine/BPF/LoopBridge/Thms.lean) connect
[Loops](Loops.md) to the [ISA codec](ISA.md) and [Extended VM](Extended.md).
The namespace is `Silmaril.Machine.BPF.LoopBridge`. Check the topic and its
[literal bytes and computed traces](../../../Silmaril/Machine/BPF/LoopBridge/Tests.lean)
from the repository root.

```sh
lake build --wfail +Silmaril.Machine.BPF.LoopBridge.Tests
lake env leanchecker --fresh Silmaril.Machine.BPF.LoopBridge.Tests
```

## Backward jump and unrolling

The initial R1 word is a scalar count. The instruction stream uses 64-bit
arithmetic. PC counts eight-byte slots.

| PC | Operation | Next PC |
| --- | --- | --- |
| 0 | R0 ← 0 | 1 |
| 1 | JEQ R1, 0, +3 | 5 if zero, otherwise 2 |
| 2 | R0 ← R0 + R1 | 3 |
| 3 | R1 ← R1 − 1 | 4 |
| 4 | JA −4 | 1 |
| 5 | EXIT R0 | terminal |

`unrolled n` replaces the guard and backward jump with exactly n copies of
slots 2 and 3. `sequence n` uses `Loops.walk` to add the terms n down to 1
modulo 2⁶⁴. For every n < 2⁶⁴, initial world, VM configuration and driver,
the following hold with either ISA profile and all instruction families enabled.

- `countdown_bytes` and `unrolled_bytes` specify the entire terminal state
  after encoding and running through `Extended.runBytes`. The respective
  sufficient budgets are 4n + 3 and 2n + 2. R0 is the sequence result,
  R1 is zero and the world is the one produced by `Extended.initial`.
- `unrolling` proves the return values and states agree after accounting
  for the different EXIT PCs. `sequence_count` gives exactly n visits.
- `countdown_no_fault` and `unrolled_no_fault` rule out VM faults, including
  undefined behavior, at **every** fuel budget. A shorter run can suspend.

The proof uses R1 as the decreasing count and relates each ADD/SUB pair to
one term of the sequence. The zero guard prevents decrement at zero. ADD
may wrap. The unrolled program is specialized to the input count. The
theorems impose no practical bound on the size of this mathematical list.
The tests compare literal encodings in both byte orders, trace both programs
at n = 2 and observe wraparound in a short prefix at the maximum count.

## Linux helper 181

`helperProgram` loads a function reference into R2, clears R3 and R4, calls
helper 181 and exits. The two-slot load has displacement 5 from PC + 1.
`helperConfig` binds slot 6 to the symbolic token 0x1000. The callback at
slots 6–9 compares its R1 index with 2 and returns 1 on equality, 0 otherwise.

`loopOracle f` accepts the bound helper and callback token with NULL context
and initialized R1–R4. It narrows R1 to u32, passes all 64 flag bits to
`Loops.bpfLoop`, threads the shared state and returns the signed result as
an R0 word. Other requests are outside this binding and rejected.
`helper_contract` characterizes all relational `Extended.RunBytes` results
under `loopEnv f`. `helper_bytes` gives the executable result with
`loopDriver f`, including the caller-saved register clobbers.

`callback_entry` relates the decoded callback execution to the same encoded
program entered at slot 6. `callback_exit` proves the return code for every
u64 index. `vmCallback` runs that callback in a fresh VM state and records
indices in the environment, newest first. `callback_bytes` proves the
complete result of the caller for every input word. For valid counts it
visits min(count, 3) elements, including the stopping index. For counts
above 2²³ it returns −E2BIG and leaves the log untouched. The tests also
start directly at CALL to exercise −EINVAL precedence for nonzero flags.

## Limits and sources

These are execution theorems within the Lean VM. The count in R1 is a test
input. Program attachment, verifier acceptance, compiler transformations,
inlining, kernel execution and real function addresses are outside the model.
The helper abstracts the environment's invocation of the callback. Its five
outer steps exclude the callback's separate budget. The concrete callback uses
no memory, and the log is instrumentation. Non-NULL contexts, general
subprogram binding, map iteration and iterator kfunc execution are outside
this example.

- RFC 9669 [instruction encoding](https://www.rfc-editor.org/rfc/rfc9669.html#section-3),
  [arithmetic and jumps](https://www.rfc-editor.org/rfc/rfc9669.html#section-4)
  and [wide immediates](https://www.rfc-editor.org/rfc/rfc9669.html#section-5.4).
- Linux v6.18, commit `7d0a66e4bb9081d75c82ec4957c50034cb0ea449`,
  [function reference](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/include/uapi/linux/bpf.h#L1346-L1354),
  [loop UAPI](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/include/uapi/linux/bpf.h#L5435-L5458),
  [helper number](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/include/uapi/linux/bpf.h#L6052)
  and [implementation and argument types](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/bpf_iter.c#L740-L775).
