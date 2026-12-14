# Forth in a Wasm component

[Download the component](../../../../examples/wasm-demos/forth-vm-component/forth.wasm)
or run it from the repository root. The same 502-byte file interprets both
programs below. The [Core worker](../../Execution/ForthVM/Defs.lean) reads
the instructions at call time. The component has no host imports, memory,
allocator, or WASI dependency.

```sh
c=examples/wasm-demos/forth-vm-component/forth.wasm
wasm-tools component wit "$c"
wasmtime run --invoke 'eval(65,21)' "$c"    # dup + on 21 returns 42
wasmtime run --invoke 'eval(110,7)' "$c"    # 6 * on 7 returns 42
wasmtime run --invoke 'eval(4,21)' "$c"     # + on one cell returns -2
```

The [module-parameterized variant](Linked/README.md) imports a Core
dictionary at instantiation and uses the same `eval` interface.

## Calling convention

```wit
export eval: func(a: u32, ax: u32) -> s64;
```

The reference scalar emitter names arguments by position. `a` is a packed
program of up to eight hexadecimal digits, **least significant first**.
`ax` is the initial cell. For example, 65 is `0x41`. The two-cell stack
starts with 21, duplicates it and then adds the two cells.

| Digit | Operation |
| --- | --- |
| 0 | Skip (trailing padding has no effect) |
| 1, 2, 3 | Duplicate, drop, swap |
| 4, 5, 6 | Add, subtract (second minus top), multiply |
| 7 | Unknown word |
| 8–f | Push 0–7 |

Arithmetic wraps modulo 2³². The return is the sole remaining cell as
a nonnegative integer, or the first fault. The signed codes are −1 for
unknown word, −2 for underflow, −3 for exceeding capacity, and −4 for an
empty or two-cell final stack. These errors are values in the component
interface. Arguments outside the unsigned 32-bit range violate that interface.

## Run concrete Forth text

The [Forth front end](../../Execution/ForthSource/README.md) compiles
admitted text into the program argument. For example, `: sq dup * ; sq`
yields `0x61` (97). Supply the 32-bit representation of −7 as the initial
cell to square it.

```sh
wasmtime run --invoke 'eval(97,4294967289)' examples/wasm-demos/forth-vm-component/forth.wasm
# 49
```

[Source.compile_correct](Source/Thms.lean) compares the signed source result
with both components on every integer input, for any certified dictionary.
Both return the same 32 bits as an unsigned number. In particular,
`1 -` on zero returns 4294967295, distinct from the unknown-word error −1.
The text compiler does not emit digit 7. Use packed code directly to call
a supplied word. [Checks](Source/Checks.lean) runs compiled text and
exercises rejection of an underflow.

```sh
lake build --wfail +Silmaril.Wasm.Component.ForthVM.Source.Thms +Silmaril.Wasm.Component.ForthVM.Source.Checks
```

## Proof and execution

- [Wrapper/Emit](Wrapper/Emit.lean) embeds the Core file, instantiates it,
  aliases its export, and applies `canon lift`. [Wrapper/Thms](Wrapper/Thms.lean)
  proves decoding and transfer of execution for any suitable scalar instance.
  Lowering preserves both i32 bit patterns. Lifting reads the i64 as signed.
- [Thms](Thms.lean) connects the checked-in binary to its encoder and to the
  reference component. The P2 checker validates the embedded Core module and
  returns precisely the declared export type.
- For **every** program and input, `may_return` constructs the specified
  return at every numeric profile. At `SingleThreaded.profile o` for any grow
  oracle and any component profile, `eval_eq` identifies the entire reference
  behaviour set with that singleton, excluding traps and divergence.
  `value_iff` equates a returned cell with capacity-respecting execution of
  the original `Forth.Eval` relation. For each refusal, compose `returns_iff`
  with the [Core characterizations](../../Execution/ForthVM/Thms.lean)
  `spec_unknown_iff`, `spec_underflow_iff`, `spec_overflow_iff`, or
  `spec_depth_iff`. These theorems start from a fresh instantiation and
  do not assume a bound on driver fuel.
- [Run](Run.lean) uses the executable reference machine with its first-choice
  oracle. Fuel bounds the driver. [Checks](Checks.lean) compares its outputs
  and the independent stack specification against hand-calculated answers.
  The native tests exercise the same file with Wasmtime 50.0.1 and
  wasm-tools 1.263.0. Native engine correctness is outside the Lean proof.

```sh
make check CHECK_TARGETS="+Silmaril.Wasm.Component.ForthVM.Thms +Silmaril.Wasm.Component.ForthVM.Checks"
lake env leanchecker --fresh Silmaril.Wasm.Component.ForthVM.Thms
examples/wasm-demos/forth-vm-component/check.sh
```

To regenerate the component, run this Lean snippet with `lake env lean`.

```lean
import Silmaril.Wasm.Component.ForthVM.Defs
#eval IO.FS.writeBinFile "forth.wasm" Silmaril.Wasm.ForthVMComponent.bytes
```

After changing the binary, recompile [Artifact](Artifact.lean) as well as
the proof. Lake does not track files read by `include_bytes`.

See the [Forth project](../../../../docs/projects/forth/README.md),
[Core execution proofs](../../Execution/ForthVM/README.md),
[Core module](../../../../examples/wasm-demos/forth-vm/forth.wat)
and the [canonical ABI](https://github.com/WebAssembly/component-model/blob/main/design/mvp/CanonicalABI.md).
