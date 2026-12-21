# Structured Forth on the resident Wasm engine

[Source.Defs](Defs.lean) compiles Forth text to the instruction pairs of
the [resident engine](../README.md). Load a program once, then enter its
main body or call its named definitions repeatedly. Code size is
independent of the number of loop iterations and recursive invocations.
The [packed interpreter](../../ForthSource/README.md) has a separate API.

## Compile and enter

`Source.compile words text bounds.code.toNat` returns
`Except Source.Error Source.Resident`. Use the same ordered
[word table](../Words/Defs.lean) when building the engine. If omitted,
the limit defaults to `maxSlots.toNat`. On success, use the following sequence.

1. Call `reset()`. For each `(op, imm)` in `r.code`, call
   `append(op, imm)` in order. Stop on any nonzero status. A failed
   append leaves the preceding instructions in place.
2. Push inputs in reading order, deepest first. Call `enter(r.entry)`
   for the top level at index zero, or look up `r.entry? "gcd"` and
   pass the returned PC to `enter`. Check every status.
3. Call `run(fuel)`. A zero status means the machine can resume with
   another budget. Status 1 means halt. Negative statuses distinguish
   faults. `drive()` has no fuel limit and may run indefinitely.
4. Read `depth()` and `peek(0)` for the top. Entering a word again
   preserves data and clears saved returns. Reset only to discard both
   code and stacks.

`r.directory` maps ordinals to names and natural instruction addresses,
starting with the anonymous top level. Named lookup uses the latest
definition, ignoring case. Calls in existing bodies keep their original
bindings. A direct entry ends when its outermost return finds no caller.

For example, compile `: gcd begin dup while swap over mod repeat drop ;`,
then push 1071 and 462 and enter `gcd`. At halt the only result is 21.
Push 14 and re-enter the same address to compute 7 from 21 and 14.

## Append another batch

Keep the resident record and the original ordered import table. Call
`r.extend words text bounds.code.toNat` to read another batch in the
current dictionary. For example, after installing `: inc 1 + ;`, extend
with `: twice inc inc ; 3 twice`. The new top level leaves 5 on top.

On success, append **only** `x.delta`, in order, without resetting.
After every append succeeds, retain `x.resident` and enter `x.entry` to
run the new top level. The original top level stays at zero. Lookup of
the empty name selects the latest top level. Old words keep their
bindings and addresses. A paused computation can instead resume at its
original PC with saved returns intact.

Compilation of an extension checks the combined size and emits only
the new bodies. It rebuilds the name table and copies the code prefix
into the new resident record. No new imports are installed. The caller
must keep the import table and physical code in sync with the record.

A failed compilation has no effect on the engine. A failed **append**
can leave a proper prefix of the new batch installed. Track how many
pairs succeeded and retry from the first refusal, or reset and reload
a complete program. Do not enter the new batch or start another
extension while the installed code is incomplete.

## Language

The [reader](Syntax.lean) shares the
[concrete Forth](../../../../Calculi/Forth/Concrete/Defs.lean)
primitive vocabulary, whitespace tokenization conventions and definition
binding order. It retains structured control so that a loop needs no
return frame. Delimiters and comment markers are separate tokens.

| Form | Meaning |
|---|---|
| `: name … ;` | Publish a definition on closing it. Its body can call an earlier binding of the same name. |
| `recurse`, `exit` | Call or return from the current definition. |
| `if … else … then` | Pop a flag and select the true arm for any nonzero value. The else arm is optional. |
| `begin … until` | Repeat while the popped flag is zero. |
| `begin … while … repeat` | Run the first part, pop a flag, and run the second part and repeat if nonzero. |
| `begin … again` | Jump back unconditionally. |
| `( … )`, `\ …` | Non-nesting comment, possibly multiline, or comment to end of line. |
| Integer | Decimal token recognized by Lean's `String.toInt?`, reduced modulo 2³². |

Control may nest, including at the top level. Definitions cannot nest or
open inside control structures. User words shadow imported names, then
core words. Syntax and numeric tokens are reserved. Provider slots follow
table order. `Words.check` validates the table before reading the program.

Core words include `dup drop swap over rot + - * / mod = < and or xor`.
Flags are −1 and 0. Order, quotient and remainder are signed. Arithmetic
wraps at 32 bits except that division by zero and MIN / −1 fault. MIN
mod −1 is zero. Each stock primitive takes one instruction. The
following stack effects show the top at the right.

| Word | Effect |
|---|---|
| `0=` | `a → flag` (true when `a` is zero) |
| `nip` | `a b → b` |
| `tuck` | `a b → b a b` |
| `2dup` | `a b → a b a b` |
| `2drop` | `a b →` empty |

There is no temporary slot for `0=`. A growing word checks the input
count, the final depth limit and the space for its highest new slot
before writing. For example, `1 2drop` faults at `2drop` with 1 still
on the stack. Push another cell and call `step()` to remove both and
advance once. Earlier successful instructions stay committed. Saved
returns survive the fault and retry.

Previously assembled sequences such as `drop drop` retain their
instruction-by-instruction behavior. Recompile old source to get the
atomic words. Addresses and fuel counts can change.

## Errors and limits

Malformed control, unresolved words, an invalid import table, an
out-of-range call ordinal or oversized code fail compilation. The size
includes private control instructions and a return after **every** body.
Absolute addresses cannot wrap in any accepted assembly.

Compilation imposes no additional depth or iteration limit. It does
not claim that programs terminate or have a particular stack effect.
Underflow, a configured data or return limit, failed allocation,
unavailable imports and arithmetic faults are dynamic. There is no
forward binding of names, return-stack data access, arbitrary memory
access, counted-loop syntax, defining words or interactive compiler
state. This is a batch dialect.

## Correspondence

[Spec](Spec.lean) defines syntax continuations and their placement.
[Semantics](Semantics.lean) executes those continuations without fetching
opcodes, computing instruction addresses or consulting the assembler.
It uses [signed Forth](../../../../Calculi/Forth/Variants/Defs.lean) for
ordinary stack and arithmetic words. It shares the scalar quotient,
remainder and provider preflight functions with the
[list machine](../Machine/Defs.lean). Unlike the signed variant, the
engine reports overflow for MIN / −1. Source fuel counts joins and loop
back edges as well as ordinary words, calls and returns.

The [public theorems](Thms.lean) cover the following.

- `assemble_success_iff` characterizes acceptance by size and valid
  definition ordinals. `compile_layout` supplies the parsed syntax,
  size bound and layout of the top level and all definitions.
- `Block.located_start` works in any enclosing code and continuation.
  `Located.fetch` covers every prospective successor. `Layout.resolved`
  connects call ordinals to bodies. `Layout.named` and
  `Layout.enter_named` cover resident lookup and re-entry.
- `compile_correct` and `Layout.run_agrees` compare every finite budget,
  including suspension and faults. They give equal statuses and data,
  unchanged code and related live and saved continuations.
  `Layout.result_iff` compares possible finite results in both directions.
  `Layout.run_control` rules out invalid PC and opcode statuses.
- `Layout.open_agrees` preserves the external request and relates
  continuations for any returned cells. `Layout.bisimulation` compares
  [relational provider steps](Providers.lean) in both directions,
  including registration changes, traps, throws, provider state and
  page reservations. The allocation decision may vary at each step.
- `Layout.extend_sound` supplies a fresh layout and the exact suffix
  and entry address. `load_result` characterizes partial or successful
  loading using the logical `Machine.append` operations. `Appended.loaded`
  preserves paused continuations. `Appended.run_agrees` covers entering
  and running the new batch on the existing data stack.

These results start with the structured syntax returned by the reader
and end at `Machine`. There is no independent text grammar theorem here.
Wasm installation, byte decoding, physical memory, linking, registration
and component correctness require the corresponding engine proofs.

The [stock-word theorems](Stock/Thms.lean) compare every
`Concrete.Prim` with `Variants.Signed.apply`. `Stock.success_iff` gives
the exact stack and growth conditions. `Stock.div_overflow` isolates
the signed variant's wrapped MIN result for MIN / −1. The variant
reports faults without a resumable state. `Stock.fault`, `Stock.retry`
and `Stock.retry_allocation` describe the engine state and what suffices
to continue. `Stock.fetch` applies at a related source continuation.

The [Core comparison](Stock/Execution/Thms.lean) starts at a resident
stock instruction with valid bounds and memory 0. `Stock.core_complete`
constructs a reduction of the emitted `stepBody` for every admissible
allocation policy. `Stock.core_sound` recovers the signed result and a
resident successor from every finite Core result. `Stock.core_fault_iff`
characterizes faults with the entire store and frame unchanged. These
statements concern the Core body, independently of the builtin adapter.

## Checks

```sh
lake build --wfail +Silmaril.Wasm.Execution.ForthEngine.Source.Thms +Silmaril.Wasm.Execution.ForthEngine.Source.Examples
lake build --wfail +Silmaril.Wasm.Execution.ForthEngine.Source.Stock.Execution.Thms
lake env leanchecker --fresh Silmaril.Wasm.Execution.ForthEngine.Source.Examples
lake env leanchecker --fresh Silmaril.Wasm.Execution.ForthEngine.Source.Stock.Execution.Thms
```

[Examples](Examples.lean) exercises factorial, Fibonacci, GCD, repeated
entry after failure, shadowing, signed arithmetic, external word
ordering and refusals. It also proves that `begin again` stays at the
same state for every budget.
