# Run Forth on WebAssembly or call WebAssembly from Forth

[Forth](README.md) · [Dialects](dialects.md) · [Semantics and compilers](semantics.md) · [WebAssembly](../wasm/README.md)

| What you want to supply | Which interpreter to use |
| --- | --- |
| A small arithmetic program at each call | [Fixed Core module or component](#run-the-same-program-in-core-and-a-component) |
| A Wasm dictionary at instantiation and a program at each call | [Linked Core module or component](#supply-a-dictionary-module) |
| Many named Wasm functions, a recursive Forth dictionary and a stack of Core values | [Lean interpreter with Wasm primitives](#call-wasm-exports-from-forth) |

Run each shell block from the repository root. Lean examples use the
[pinned toolchain](../../../lean-toolchain).

## Run the same program in Core and a component

With Node.js on the path, [run the text compiler](../../../tools/forth-vm/Run.lean).
The driver calls the fixed Core bytes in Node and compares the result with
the 32-bit signed Forth interpreter.

```sh
lake build --wfail +Silmaril.Wasm.Execution.ForthSource.Defs +Silmaril.Wasm.Execution.ForthVM.Bytes
lake env lean -DwarningAsError=true --run tools/forth-vm/Run.lean ': sq dup * ; sq' -7
lake env lean -DwarningAsError=true --run tools/forth-vm/Run.lean '7 swap -' 10
```

The square returns 49. The second run prints
`code=0x0000053f  fuel=4  i64=4294967293  signed=-3`.
The same 32 bits represent −3 in Forth and widen with zeros to
4294967293 in Wasm. Fuel counts source transitions. To see a compiler
rejection, replace the text with `'+'`. One input cannot supply both
operands. The driver exits with status 1 before invoking Node.

Call the [standalone component](../../../examples/wasm-demos/forth-vm-component/forth.wasm)
with Wasmtime 50.0.1. Its interface is `eval(a: u32, ax: u32) → s64`.
Pass 97 for `0x61`, 1343 for `0x53f` and 4294967289 for the bits of −7.

```sh
c=examples/wasm-demos/forth-vm-component/forth.wasm
wasmtime run --invoke 'eval(97,4294967289)' "$c"
wasmtime run --invoke 'eval(1343,10)' "$c"
wasmtime run --invoke 'eval(4,10)' "$c"
```

The results are 49, 4294967293 and −2. Program 4 is the bare addition
that the compiler rejected. Direct callers can supply any 32-bit code.

### What fits?

The [text front end](../../../Silmaril/Wasm/Execution/ForthSource/README.md)
screens every definition. It accepts calls, literals 0–7 and
`dup drop swap + - *`. It expands reached calls within 64 transitions
including returns and halt, emits at most eight instructions, checks
operands and enforces depth at most two with exactly one final cell.
It rejects branches and reached recursive cycles.

Each hexadecimal digit of the program encodes one operation, **low
digit first**. Zero skips, 1–6 select the six primitives in order,
and 8–f push 0–7. Arithmetic wraps modulo 2³². Reaching 7 in the
standalone VM returns −1. Underflow returns −2, capacity overflow
−3 and wrong final depth −4. These are ordinary signed results.

[Core entry theorems](../../../Silmaril/Wasm/Execution/ForthSource/Thms.lean)
construct an execution at every numeric profile. Under the host-free
deterministic profile they characterize every terminal configuration.
[Component source agreement](../../../Silmaril/Wasm/Component/ForthVM/Source/Thms.lean)
covers all accepted texts, integer inputs, grow oracles and component
profiles under that Core profile. Signed Forth agrees at every budget
at least `p.fuel`. The standalone component has a single behavior.
The linked component returns the same bits with its store unchanged
for any certified dictionary. Accepted text never emits digit 7.

## Supply a dictionary module

Digit 7 in the linked VM calls `word(top)` and replaces the top cell.
To exercise it, pass packed code directly. Try `0x471` (`dup word +`)
on input 7 with two providers.

```sh
d=examples/wasm-demos/forth-linked
node "$d/run.mjs" "$d/inc.wasm" 0x471 7
node "$d/run.mjs" "$d/double.wasm" 0x471 7
```

The [Core worker](../../../Silmaril/Wasm/Execution/ForthLinked/README.md)
imports the **function** `dict.word : i32 → i32` from an instance.
The [linked component](../../../Silmaril/Wasm/Component/ForthVM/Linked/README.md)
imports the **Core module** `dict` and instantiates it inside the
component. With [wasmtime-py](https://github.com/bytecodealliance/wasmtime-py)
51.0.0 installed, run the same two files.

```sh
c=examples/wasm-demos/forth-vm-component
d=examples/wasm-demos/forth-linked
python3 "$c/linked.py" "$d/inc.wasm" 0x471 7
python3 "$c/linked.py" "$d/double.wasm" 0x471 7
```

Both pairs give 15 and 21. Supply your own module exporting `word`
in place of `inc.wasm`. To use a Core provider with imports, instantiate
it first and pass the instance to [`link`](../../../examples/wasm-demos/forth-linked/run.mjs).
The [component certificate](../../../Silmaril/Wasm/Component/ForthVM/Linked/Defs.lean)
checks an import-free module, successful preparation without a start
and the exact function type.

### When is the provider comparison two-way?

- [Core](../../../Silmaril/Wasm/Execution/ForthLinked/Thms.lean)
  simulates each finite guest run when host calls preserve the existing
  function instances. At a deterministic host-free profile a given run
  fixes the terminal result and store. For all programs, `adequate`
  requires the word to finish on an invariant and restore it on normal
  return. The signature alone gives no termination guarantee.
- [Component](../../../Silmaril/Wasm/Component/ForthVM/Linked/Thms.lean)
  preserves and reflects finite Core observations after fresh
  instantiation, including the shared store. An uncaught exception
  becomes a component trap. The guest comparison inherits the
  determinism and termination conditions above. Increment and doubling
  have all-input proofs. Persistent state across repeated component
  calls is exercised by native tests.
- An empty stack at digit 7 gives −2 without calling the word.
  A reached provider trap propagates. Earlier writes survive.
  A missing or incompatible import can prevent instantiation altogether.

## Call Wasm exports from Forth

The [function interpreter](../../../Silmaril/Wasm/Execution/ForthFunctions/README.md)
takes a Core module as data. Use `start?` for checked startup and
`exportRules` to expose functions by name, or call `.prim "name"` from
your own dictionary. The examples change the module behind the same word.

```sh
lake build --wfail +Silmaril.Wasm.Execution.ForthFunctions.Examples
lake env lean -DwarningAsError=true --stdin <<'LEAN'
module
meta import Silmaril.Wasm.Execution.ForthFunctions.Examples
open Silmaril.Wasm.Execution.ForthFunctions.Examples

#eval probe false [.call "calculate"]
#eval probe true [.call "calculate"]
#eval probe false [.lit (.i32 8), .prim "fail", .call "calculate"]
LEAN
```

The top cells are 13 and 7, above 20 and 99. The third call writes 8
to the global and traps. Its argument is consumed, the suffix `[99]`
survives and the world records the trap. The following word never runs.

- [Admission and execution](../../../Silmaril/Wasm/Execution/ForthFunctions/Thms.lean)
  use the actual runtime function type. Arguments and results are reversed
  on the stack. Preflight faults leave it intact. `run?` takes a Forth
  budget and a budget per Core invocation. Suspension returns a cursor.
  No completed Wasm reply gives `none`. For a valid store, fixed grow
  oracle and host-free execution, `exec_iff` characterizes finite replies
  by the existence of sufficient budgets.
- [Typed safety](../../../Silmaril/Wasm/Execution/ForthFunctions/Typed/Thms.lean)
  needs typed code, frames and dictionary, a fitting stack and a valid
  store extending the linked store. Traps, valid throws and suspension
  remain possible.
- [Institutional models](../../../Silmaril/Wasm/Execution/ForthFunctions/Models/Thms.lean)
  equate independent runs, executable replies, powerset results and
  tree returns from the linked store. For rewrites after arbitrary
  mutations use [`live`](../../../Silmaril/Wasm/Execution/ForthFunctions/Views/Thms.lean).
  It compares full replies at **every valid store extension** with no
  pending failure. Equality at startup can break after a global write.
  Observing just stacks and fault tags can hide the write itself.

### Call the packed interpreter as a Forth word

This proof combines the text compiler with the
[exported `eval` word](../../../Silmaril/Wasm/Execution/ForthFunctions/Packed/Thms.lean).
It characterizes all finite outer replies on every input and stack
suffix, including the unchanged Wasm store.

```sh
lake build --wfail +Silmaril.Wasm.Execution.ForthSource.Thms +Silmaril.Wasm.Execution.ForthFunctions.Packed.Thms
lake env lean -DwarningAsError=true --stdin <<'LEAN'
module
import Silmaril.Wasm.Execution.ForthSource.Thms
import Silmaril.Wasm.Execution.ForthFunctions.Packed.Thms
open Silmaril.Wasm Silmaril.Wasm.Execution ForthFunctions Packed
open Silmaril.Calculi.Forth.Variants

example {s : String} {p : ForthSource.Program} (h : ForthSource.compile s = .ok p)
    (x : Int) (o : SingleThreaded.GrowOracle) (tail : List Core.Val) :
    ∃ v : BitVec 32, Signed.interpret 32 s p.fuel [x] = .ok [v.toInt] ∧
      ∀ r, Models.computed (linked o) evalWord (inputs p.code (BitVec.ofInt 32 x) tail) r ↔
        r = output (v.setWidth 64) tail := by
  obtain ⟨v, hv, _, bits⟩ := ForthSource.compile_correct h x
  refine ⟨v, hv _ (Nat.le_refl _), fun r => ?_⟩
  rw [eval_iff, bits]
LEAN
```

## Check the published files

With the tools above, WABT 1.0.39 and wasm-tools 1.263.0, run the
artifact checks and provider regressions.

```sh
examples/wasm-demos/forth-vm/check.sh
examples/wasm-demos/forth-linked/check.sh
examples/wasm-demos/forth-vm-component/check.sh
wasm-tools validate examples/wasm-demos/forth-vm-component/linked.wasm
python3 examples/wasm-demos/forth-vm-component/linked.py
```

The [Core](../../../Silmaril/Wasm/Execution/ForthVM/README.md) and
[component](../../../Silmaril/Wasm/Component/ForthVM/README.md)
guides link the byte decoding, validation and execution proofs.
The proofs concern the Lean semantics. Native tests check particular
engine runs. Rebuild the component artifact modules after changing
a binary because Lake does not track `include_bytes` inputs.
