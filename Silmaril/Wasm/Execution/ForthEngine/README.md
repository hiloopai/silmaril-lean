# Resident Forth engine

This interface describes a program and two stacks in one private Wasm
memory32. The [packed interpreter](../ForthVM/README.md) has a different ABI.
See the [Forth project](../../../../docs/projects/forth/README.md) for the
abstract language and other implementations.

## Memory layout

The program and stacks share sixteen-byte records with four i32 lanes.
Record zero is the header. Indices start at zero.

| Byte offset within record | Header | Record `i + 1` |
| --- | --- | --- |
| 0 | instruction address | opcode at `i` |
| 4 | data depth | immediate at `i` |
| 8 | return depth | data cell `i` |
| 12 | program length | return address `i` |

Stacks grow from index zero toward higher indices. The top is at depth
minus one. All lanes grow together, so a stack can expand without moving
the program or the other stack. This costs sixteen bytes per record even
when only one lane is in use. One page holds 4,095 payload records.
`Bounds.valid` permits any independent counts from zero to 2²⁸ − 1.
`Bounds.growing` uses the three address-space maxima. Actual allocation
can fail sooner.

[Defs](Defs.lean) fixes the raw instruction pair, opcode numbers and signed
status codes. [Thms](Thms.lean) proves that distinct locations occupy
disjoint aligned intervals, that checked addresses fit in i32, and that
opcodes round-trip and status codes are distinct. These layout and encoding
theorems alone make no claim about allocation, Wasm execution or linking.

```sh
make check CHECK_TARGETS='+Silmaril.Wasm.Execution.ForthEngine.Thms'
lake env leanchecker --fresh Silmaril.Wasm.Execution.ForthEngine.Thms
```

## Core instruction bodies

[Step](Step/Defs.lean) emits eight [individual operations](Step/Command.lean).
All parameters are i32. Inspections `depth()` and `pc()` return i32.
`peek(i)` indexes from the top and returns the unsigned cell in an i64,
or −1 if absent. All other operations return an i32 status.

- `reset()` clears the header. It retains the allocated pages and leaves
  old values outside the new live ranges.
- `append(op, imm)` appends one raw instruction pair to the resident code.
  Fetch diagnoses unsupported opcodes and invalid targets at execution time.
- `push(x)` pushes a data cell. `enter(pc)` checks a code address, clears
  the return stack and keeps both the data stack and resident program.
- `step()` checks the PC, fetches the opcode and selects a body in at most
  five unsigned opcode comparisons. A call pushes a return address on the
  private stack. Forth recursion does not recurse on the Wasm call stack.

| Tag | Operation |
| --- | --- |
| 0–5 | halt, literal, dup, drop, swap, over |
| 6–10 | +, −, *, =, signed < |
| 11–15 | jump, jump if zero, call, return, builtin |
| 16–21 | signed /, signed remainder, and, or, xor, rot |

Arithmetic wraps modulo 2³². Binary words take the top as the right operand.
True is −1. Division truncates toward zero. A conditional jump consumes the
flag and checks the target only when taken. Returning at depth zero halts.
A call in the last slot can save a one-past-end address. Attempting to
return there fails. Falling off the program also fails at the next fetch.

| Status | Meaning |
| --- | --- |
| 0, 1 | continue or operation succeeded, halt |
| −1, −2, −3 | invalid address, unsupported opcode, data underflow |
| −4, −5, −6 | configured data, return or code limit reached |
| −7, −8 | memory growth refused, unavailable builtin |
| −9, −10 | zero divisor, signed quotient overflow |

Ordinary failures retain the old PC and stacks. The failing step can be
retried. For example, append `(13,2) (0,0) (2,0) (8,0) (14,0)`, enter at
0 and step twice. The call succeeds, then `dup` returns −3. Push 9 and
resume to square it. Enter at 0 again to square the previous result.

### Growth and linking

[Room](Room/Defs.lean) requests only the missing pages, after the logical
limit check. A memory maximum of one page allows slot indices 0 to 4094.
With large logical bounds the next write gets −7. With a matching logical
limit it gets −4, −5 or −6 before attempting growth.
[Grant.refused_iff](Room/Thms.lean) covers the declared maximum and the
deterministic allocation oracle. Nondeterministic profiles can permit
both outcomes of a growth request.

The builtin leaf inserts a supplied Core expression with empty operands.
It can read the immediate word index. The adapter is responsible for
checking availability and arities, reserving space and committing PC and
depth. Provider effects can survive a trap or throw. Memory privacy and
the absence of reentry must be justified when linking a provider.

### Proof boundaries

[Step.Thms](Step/Thms.lean) proves lookup on every i32 tag, safety of
ordinary operand accesses and arithmetic, and preservation of the live
slot counts. It relates expression evaluation and ordered writes to
Core steps under explicit load and store premises. Destination/value
pairs are prepared before any write, so swaps and rotations see the old
stack. [Room.Thms](Room/Thms.lean) constructs a Core path for each grant
or refusal. These results alone do not prove an installed export or a
particular provider correct.

[Examples](Step/Examples.lean) run the emitted bodies using the Core
interpreter on a persistent store, including failures and recovery.

```sh
make check CHECK_TARGETS='+Silmaril.Wasm.Execution.ForthEngine.Step.Examples'
lake env leanchecker --fresh Silmaril.Wasm.Execution.ForthEngine.Step.Examples
```

### Whole-body execution

[Step.Execution.Thms](Step/Execution/Thms.lean) connects a permitted
[effect](Step/Effect.lean) to reductions of the entire Core body.
`basic_steps` takes the actual frame, store and memory lookup, a
[represented image](Memory/Defs.lean), live counts, valid bounds and the
command arguments at the start of the locals. It covers all eight commands.
An ordinary effect changes only the private memory. A read-only query
leaves the store unchanged. At an external leaf, the premise is a Core
path of the supplied adapter to the specified result, store and frame.

The [allocation policy](Step/Execution/Allocation.lean) takes a number of
additional pages. At a fixed memory, `effect_exists` realizes any policy
that selects allowed outcomes. `effect_allocator` matches each observed
ordinary effect to such a policy. With deterministic growth, `oraclePermit`
combines the failure oracle and the declared maximum, and `effect_unique`
determines the exact post-memory, image and status. The [page-boundary
tests](Step/Execution/Examples.lean) exercise both reasons for refusal,
retry, and retention of pages after reset.

```sh
make check CHECK_TARGETS='+Silmaril.Wasm.Execution.ForthEngine.Step.Execution.Examples'
lake env leanchecker --fresh Silmaril.Wasm.Execution.ForthEngine.Step.Execution.Examples
```

### List-machine correspondence

[Step.Correspondence.Thms](Step/Correspondence/Thms.lean) proves both
directions between the [list machine](Machine/README.md) and ordinary
memory effects. `basic_effect_iff` ranges over admissible growth choices.
`basic_deterministic_iff` uses the oracle and the current memory maximum.
The destination is represented again, with the exact page count, ready
for a new operation. `basic_query` covers inspections.
`basic_external_iff` identifies a builtin by the logical fetch, including
a word whose preflight will fail.

```sh
make check CHECK_TARGETS='+Silmaril.Wasm.Execution.ForthEngine.Step.Correspondence.Thms'
lake env leanchecker --fresh Silmaril.Wasm.Execution.ForthEngine.Step.Correspondence.Thms
```

### Installed calls

[Single](Single/README.md) proves both directions between finite Core
invocations of all eight basic exports and the list machine with a
provider world. The representation holds again after each reply.
