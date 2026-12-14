# Run concrete Forth text on the fixed Wasm interpreter

`Silmaril.Wasm.Execution.ForthSource.compile` turns Forth source into
the first argument of the [fixed interpreter](../ForthVM/README.md).
For example, `: sq dup * ; sq` compiles to `0x61`. Calling the Wasm
export `eval(0x61, -7)` returns 49. The module bytes stay the same
across programs.

[Forth project](../../../../docs/projects/forth/README.md) ·
[Reader](../../../Calculi/Forth/Concrete/Defs.lean) ·
[Signed cells](../../../Calculi/Forth/Variants/README.md) ·
[Finite stack types](../../../Calculi/Forth/Typed/README.md)

## Acceptance and results

[Defs.lean](Defs.lean) exposes `compile (text : String) : Except Error Program`.
On success, `p.ops` is the inlined instruction list, `p.code` is the
32-bit argument, and `p.fuel` is a sufficient budget for the ordinary
signed Forth machine. The compiler needs no Wasm execution or proof imports.

1. The [batch reader](../../../Calculi/Forth/Concrete/Defs.lean) splits on
   whitespace and folds names to lower case. Separate `:` and `;` from
   other words. Calls keep the addresses resolved at definition time.
2. Screen the main body and **every** dictionary entry. Allow `dup`,
   `drop`, `swap`, `+`, `-`, `*`, calls and integer literals from 0
   through 7. Reject branches, other primitives and out-of-range
   literals before converting the program to 32-bit cells.
3. Follow calls from the entry point with one budget of 64 source
   transitions, including calls, returns and the final halt. This
   bounds even a chain of calls that repeatedly expands empty bodies.
   A reached recursive cycle exhausts the budget. Unused bodies are
   screened but never expanded. The budget does not bound parsing,
   screening or the cost of dictionary lookup.
4. Require at most eight emitted instructions. Check every stack
   depth from one input cell, including the depth after the last
   instruction. Accept only when every operand is available, no
   depth exceeds two and exactly one result remains.

The first instruction occupies the lowest four bits. Digits 1–6
denote the six primitives in the order above. Digits 8–15 push
0–7. Unused high bits are zero. The compiler emits no skip or
unknown instruction. An empty program is the identity.

| Text | Compiled code or rejection | Behavior |
|---|---|---|
| `: sq dup * ; sq` | `0x61` | Square, wrapping modulo 2³² |
| `7 swap -` | `0x53f` | Subtract the input from 7 |
| `drop 0` | `0x82` | Replace the input with zero |
| `dup * dup * dup * drop 7` | `0xf2616161` | Use all eight slots |
| `+` | `.underflow .add` | Only one operand |
| `dup dup drop drop` | `.capacity` | Would need a third cell |
| `drop` | `.resultDepth 0` | No result |
| `4294967296 +` | `.literal 4294967296` | Would wrap to zero |
| `: loop recurse ; loop` | `.expansionLimit` | No finite expansion |

Any integer input is reduced modulo 2³². The signed Forth result
uses the two's-complement representative. The Core result is the
same 32 bits zero-extended to i64. For example, with input 10,
`7 swap -` yields −3 in Forth and 4294967293 in Wasm. Negative i64
values are reserved for VM refusals, which admitted programs cannot
produce. This front end targets the fixed interpreter's arithmetic
subset. It does not implement a full standard Forth system or compile
arbitrary Wasm modules.

## Execute the generated arguments

Run this recipe from the repository root with the pinned Lean
toolchain and Node.js. It instantiates the actual
[`ForthVM.bytes`](../ForthVM/Bytes.lean) using the built-in WebAssembly
engine, invokes `eval` and compares the return with the independent
signed interpreter. Only the two numerical arguments vary. No npm
packages, WAT assembler or generated module are needed.

```sh
lake build --wfail +Silmaril.Wasm.Execution.ForthSource.Defs +Silmaril.Wasm.Execution.ForthVM.Bytes
tmp=$(mktemp -d)
cat > "$tmp/Run.lean" <<'LEAN'
module
import Silmaril.Wasm.Execution.ForthSource.Defs
import Silmaril.Wasm.Execution.ForthVM.Bytes
meta import Silmaril.Wasm.Execution.ForthSource.Defs
meta import Silmaril.Wasm.Execution.ForthVM.Bytes

open Silmaril.Wasm.Execution
open Silmaril.Calculi.Forth.Variants

public def main (args : List String) : IO Unit := do
  let [text, arg] := args | throw (IO.userError "expected Forth text and an integer")
  let some input := arg.toInt? | throw (IO.userError "invalid integer")
  match ForthSource.compile text with
  | .error e => throw (IO.userError (reprStr e))
  | .ok p =>
    let .ok [n] := Signed.interpret 32 text p.fuel [input]
      | throw (IO.userError "unexpected signed Forth result")
    let bytes := String.join (ForthVM.bytes.data.toList.map (fun b => b.toBitVec.toHex))
    let js := "
      const [hex, code, input] = process.argv.slice(1)
      const moduleBytes = Buffer.from(hex, 'hex')
      const vm = new WebAssembly.Instance(new WebAssembly.Module(moduleBytes))
      console.log(vm.exports.eval(Number(code), Number(input)).toString())"
    let raw ← IO.Process.run { cmd := "node", args := #["-e", js, bytes,
      toString p.code.toNat, toString (BitVec.ofInt 32 input).toNat] }
    unless raw.trimAscii.toString == toString (BitVec.ofInt 32 n).toNat do
      throw (IO.userError "Wasm and signed Forth disagree")
    IO.println s!"code=0x{p.code.toHex}  fuel={p.fuel}  i64={raw.trimAscii.toString}  signed={n}"
LEAN
lake env lean --run "$tmp/Run.lean" ': sq dup * ; sq' -7
lake env lean --run "$tmp/Run.lean" '1 +' 2147483647
lake env lean --run "$tmp/Run.lean" 'dup * dup * dup * drop 7' 32
```

Expected output from the three invocations is

```text
code=0x00000061  fuel=5  i64=49  signed=49
code=0x00000049  fuel=3  i64=2147483648  signed=-2147483648
code=0xf2616161  fuel=9  i64=7  signed=7
```

## Check the theorems

```sh
lake build --wfail +Silmaril.Wasm.Execution.ForthSource.Thms +Silmaril.Wasm.Execution.ForthSource.Examples
lake env leanchecker --fresh Silmaril.Wasm.Execution.ForthSource.Examples
```

[Spec.lean](Spec.lean) states the certificate and
[Thms.lean](Thms.lean) gives the public theorems.

- `compile_iff` characterizes success by the reader result, screening,
  finite expansion, cost, size and stack checks. `expand_iff` also
  works with an arbitrary expansion budget and saved continuations.
- `Expands.erase` compares the original signed machine with the
  flattened code at their respective budgets, even on inputs that
  cause a fault. `unpack_pack` recovers the exact VM instruction list
  for every encodable length.
- `Certificate.finite` gives a shared `Typed.Finite` derivation for
  the original signed program, including dictionary calls. Each
  primitive profile preserves arbitrary stack tails. Capacity is an
  additional property checked on the expanded sequence.
- `compile_correct` and `interpret_eq` compare the actual signed
  text runner with the VM specification, for all inputs and all
  source budgets at least `p.fuel`. `compile_safe` gives the VM's
  `Fits` predicate and successful singleton evaluation.
- `invoke_steps` gives a Core execution to the same result for any
  numeric profile and host semantics. `invoke_finishes_iff` specifies
  **all** terminal configurations under the host-free deterministic
  profile, for any grow oracle.
- Under that profile, `export_may_iff` characterizes every possible
  observation of calling `"eval"` by name. `runInvoke_complete` shows
  that Lean's executable Core interpreter returns the same value for
  some Core fuel. It gives no uniform Wasm step bound. The
  [VM theorems](../ForthVM/Thms.lean) supply decoding, validation,
  instantiation, typing, safety and absence of divergence.

[Examples.lean](Examples.lean) includes kernel proofs for the square
definition and underflow, plus executable checks for shadowing,
wrapping, malformed source and boundary cases. The formal conclusions
concern the repository's Lean semantics. Running the bytes in Node
is a separate implementation check.
