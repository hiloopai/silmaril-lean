# Run Forth in a resident Wasm interpreter

Use the [Node host](../../../tools/forth-engine/) to run a file, resume a
paused computation or call a named definition repeatedly. Lean emits the
[Core interpreter](../../../Silmaril/Wasm/Execution/ForthEngine/README.md)
for a chosen word table and resource policy. Programs are data. The same
interpreter can load many programs, and the same program can run in many
instances. The [Forth project](../../../docs/projects/forth/README.md)
covers the other interpreters.

## Run a file

Use the pinned Lean toolchain and Node 22 or newer. Run these commands from
the repository root. There are no npm dependencies.

```sh
# Build the Lean imports and run the acceptance tests.
sh examples/wasm-demos/forth-engine/check.sh

run=tools/forth-engine/run.mjs
demo=examples/wasm-demos/forth-engine
node "$run" "$demo/gcd.fth"
node "$run" --entry gcd --push 27 --push 18 "$demo/gcd.fth"
node "$run" --registered --dict signed --text '17 3 /mod'
node "$run" --config "$demo/counter.json" --text '5 tick tick'
node "$run" --registered --device 20001 --drive "$demo/device/sieve.fth"
```

The signed stacks, **top first**, are `[21]`, `[9]`, `[5,2]`, `[8]`
and `[2262]`. The [sieve](device/sieve.fth) counts primes through 20,000
using a [separate Wasm heap](../../../Silmaril/Wasm/Execution/ForthEngine/Device/README.md).
The JSON report includes status, numeric code, PC, full depth and up to 32
stack cells. Use `-` for standard input. For option values starting with
a minus sign use `--push=-19` or `--text='-19 3 /'`.

The [Lean reader](../../../Silmaril/Wasm/Execution/ForthEngine/Source/README.md)
supports colon definitions, early binding, `RECURSE`, `EXIT`,
`IF … ELSE … THEN`, `BEGIN … UNTIL`, `BEGIN … WHILE … REPEAT` and
`BEGIN … AGAIN`. [gcd.fth](gcd.fth) implements Euclid's algorithm.
Cells wrap at 32 bits. Built-in `/` truncates toward zero and `MOD` gives
the signed remainder. Spaces separate tokens, including comment delimiters.

## Pause, inspect and retry

```sh
node "$run" --interactive --fuel 3 "$demo/gcd.fth"
```

The first pause is inside `gcd`. Enter these commands at the prompt.

```text
stack
run 1000
enter gcd
push 35
drive
text 10 +
run
push 7
drive
quit
```

The first two results are 21 and 7. `text` installs a new program without
executing it. The addition fails with `underflow` and leaves 10 on the stack.
Pushing 7 and retrying the same instruction gives 17.

| Operation | Effect |
| --- | --- |
| `run [FUEL]`, `step` | Resume from the current PC, keeping return frames |
| `drive` | Run until halt, a fault or an abrupt provider exit |
| `enter [NAME]`, `at PC` | Restart at main, a definition or an absolute address. On success, keep data and discard return frames |
| `words`, `stack [N]` | Inspect the latest name bindings or the top N data cells |
| `add FORTH` | Append a batch, keeping the current PC, both stacks and earlier code |
| `latest` | Enter the latest batch, keeping data and discarding return frames |
| `eval FORTH` | Append, enter the batch and run with the default session fuel |
| `retry` | Resume an incomplete append without entering the batch |
| `text FORTH`, `load FILE` | Compile, then replace the program, definitions and both stacks. Keep the Core instance, registration and providers |

To start with an empty dictionary of user words, run
`node "$run" --interactive --text ''`. Enter `eval : sq dup * ; 5`
and then `eval sq` to leave 25. Each batch must be syntactically complete.
Use `add` while paused, then `run` to finish the original computation.
Old calls keep their original bindings even when later definitions reuse names.

A compile error preserves the current program. If `load` or `text` fails
partway through installation, only the installed prefix remains and the name
directory is empty. An incomplete `add` or `eval` keeps the old directory
and reports the number of instructions installed from the new batch. See
[Extending a dictionary](#extending-a-dictionary) for recovery.

Batch execution defaults to 1,000,000 steps. Exit codes are 0 on halt, 2 on
fuel exhaustion and 1 on error. In interactive mode, `quit` or EOF ends the
session successfully. `--drive` removes the fuel limit. A loop can run
forever. Fuel counts interpreter steps and cannot interrupt a provider call.

## Resource limits and linked words

[The example configuration](counter.json) names a
[stateful Wasm provider](../forth-linked/counter.wat). Each word has a Forth
name, a case-sensitive Core module/export pair, and i32 input and output
counts. The order of the array fixes the word indices. Arguments and results
cross the boundary deepest first. The CLI loads standalone Wasm files relative
to the configuration file. The JS API accepts already instantiated providers.

- `--dict signed` or `--dict unsigned` adds `word-max`, `assert`, `/mod`
  and `quot`. Both providers use the same table. `/mod` leaves the quotient
  above the remainder.
- `--device N` adds `!` (value, index) and `@` (index) over N cells of
  separate private memory. Out-of-range indices trap.
- `--registered` selects the private function-reference table and calls
  `initialize()`. Direct imports are the default. Both modes require all
  providers at instantiation. The console's `init` repeats registration.
- `bounds.code`, `bounds.data` and `bounds.returns` independently limit
  the three counts. Each defaults to 2²⁸ − 1. `maxPages` optionally caps
  private memory32 growth. One page has room for 4,095 instructions and
  4,095 entries on **each** stack.

For a deterministic allocation failure, set only `{"maxPages":1}` in a
configuration file and use `--drive --text 'begin 1 again'`. The 4,096th
push returns `allocation` (−7). With `bounds.data` set to 4,095 it returns
`dataLimit` (−4) first. See the
[Core ABI and status table](../../../Silmaril/Wasm/Execution/ForthEngine/README.md#core-instruction-bodies).

## Embed the engine

Run this ES module from the repository root, for example with
`node --input-type=module` reading standard input.

```js
import assert from 'node:assert/strict';
import { Compiler } from './tools/forth-engine/compiler.mjs';
import { Engine, Status } from './tools/forth-engine/engine.mjs';

const compiler = new Compiler();
try {
  const dict = await compiler.dict('signed');
  const build = await compiler.build({ words: dict.words, registered: true });
  const vm = new Engine(build, { dict: new WebAssembly.Instance(dict.module) });
  const program = await build.compile(': divide 3 /mod ; 17 divide');
  assert.equal(vm.load(program), Status.ok);
  assert.equal(vm.initialize(), Status.ok);
  assert.equal(vm.run(1), Status.ok);
  assert.equal(vm.drive(), Status.halt);
  assert.deepEqual(vm.stack(), [5, 2]);
  assert.equal(vm.enter('DIVIDE'), Status.ok);
  assert.equal(vm.drive(), Status.halt);
  assert.deepEqual(vm.stack(), [1, 2, 2]);
  const batch = await build.extend(vm.resident, ': twice dup + ; twice');
  assert.equal(vm.extend(batch), Status.ok);
  assert.equal(vm.enter(batch.entry), Status.ok);
  assert.equal(vm.drive(), Status.halt);
  assert.deepEqual(vm.stack(), [2, 2, 2]);
} finally {
  await compiler.close();
}
```

`Compiler` keeps a single Lean process for builds and text compilation.
`build.compile(text)` fixes the ordered word layout and code bound. The
engine and compiled programs remain usable after closing the compiler.
To save a dictionary for later use, keep `build.bytes`, `build.layout`
and the JSON-serializable `program`. Restore the build with
`{ module: new WebAssembly.Module(bytes), layout }` and load the program.
This saves code and definitions. It does not snapshot a running VM or provider.

`peek(i)` returns an unsigned number or `null` for a missing cell.
`stack(limit)` shows signed values. Mutating operations return raw status
codes. A registered instance starts with empty slots. Loading and resetting
do not register words or undo registration. `reset()` and `append(op, imm)`
are also available for callers with raw instructions.

### Extending a dictionary

`build.extend(vm.resident, text)` calls Lean's
[`Source.Resident.extend`](../../../Silmaril/Wasm/Execution/ForthEngine/Source/Defs.lean)
with the original imports and combined code limit. It sends the old program
to Lean and receives only the new instructions, entry and combined directory.
Extending a large dictionary still takes work proportional to the old program.

`vm.extend(batch)` requires the same resident object used for compilation.
It appends only `batch.delta` and publishes `batch.resident` on success.
The PC and both stacks stay intact. Resume with `vm.run(fuel)` or enter
`batch.entry`. `vm.enter('')` selects the latest top level, while
`vm.enter()` starts the original program at zero.

On refusal, `vm.pending` reports `{installed, total}` for this batch.
The old resident remains usable. Raw append, a different extension and
entry into the partial suffix are blocked. Call `vm.extend()` to retry from
the first refusal. A hard page cap will keep refusing. To discard a partial
batch, reload `vm.resident`, which clears both stacks. A successful raw
`append` outside this protocol invalidates `vm.resident`. Load a complete
program before extending again. Loading plain JSON takes a snapshot. Use
`vm.resident` as the base when extending a restored program.

## What the checks establish

[The test](test.mjs) instantiates the unchanged output of
[`Module.emit`](../../../Silmaril/Wasm/Execution/ForthEngine/Module/Build/Defs.lean).
It compares status, PC and data after each fuel slice with an
[independent list machine](Reference.lean). It also exercises large programs,
deep recursion, page refusal, signed division, repeated calls, real providers,
traps and retries. In the nested example one interpreter calls the other's
`run` export as a word. A callback in the inner instance raises a tagged
exception that reaches the outer caller.

These are finite runtime checks. The JS host, the Lean I/O adapter and Node's
Wasm implementation have no correctness proof here.

Only load trusted modules and compiled programs. The layout comparison
catches accidental table mismatches. Wasm checks import types, but that
alone cannot establish the [provider contract](../../../Silmaril/Wasm/Execution/ForthEngine/Words/README.md).
A provider must preserve the interpreter's private state and bindings even
on abrupt exit. Engine calls reject reentry. Traps and exceptions propagate
to JS. A failing word may already have changed its own state, so retrying
can repeat effects. Engine fuel and memory limits do not bound provider
resources. Node also imposes limits on Wasm types and module size.
