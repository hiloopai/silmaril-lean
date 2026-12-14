# A Forth component with a module-valued dictionary

[One 587-byte component](../../../../../examples/wasm-demos/forth-vm-component/linked.wasm)
accepts a **Core module** named `dict` at instantiation. At each call to
`eval(a: u32, ax: u32) -> s64`, it interprets the [packed program](../README.md)
in `a`, starting with the cell `ax`. Digit 7 replaces the top cell with
`dict.word(top)`. On an empty stack it returns −2 without calling the word.
The other digits, eight-slot limit, and two-cell stack are unchanged.

## Try it

Run these commands from the repository root with wasm-tools 1.263.0 and
[wasmtime-py](https://github.com/bytecodealliance/wasmtime-py) 51.0.0.

```sh
c=examples/wasm-demos/forth-vm-component
d=examples/wasm-demos/forth-linked
wasm-tools validate "$c/linked.wasm"
wasm-tools print "$c/linked.wasm"
python3 "$c/linked.py" "$d/inc.wasm"    0x471 7   # dup word + returns 15
python3 "$c/linked.py" "$d/double.wasm" 0x471 7   # same program returns 21
python3 "$c/linked.py"                            # regression tests
```

Supply any compatible Core module in place of `inc.wasm`. A minimal one is

```wat
(module
  (func (export "word") (param i32) (result i32)
    local.get 0 i32.const 1 i32.add))
```

The root declares the module type, imports `dict`, instantiates it, and
passes its instance to the embedded [Core interpreter](../../../Execution/ForthLinked/README.md).
The interpreter calls the imported Wasm function directly. Only `eval` crosses
the canonical ABI. The [Python example](../../../../../examples/wasm-demos/forth-vm-component/linked.py)
registers a compiled module with Wasmtime's component linker. It implements
neither the word nor the interpreter. Native tests cover missing and
incompatible modules, wrapping arithmetic, Forth faults, a provider trap,
and persistent counter state across calls on one instance.

## Lean contract

[Emit](Emit.lean) builds the component bytes. [Run](Run.lean) feeds a
separate dictionary binary and two cells to the executable component driver.
It returns an optional call outcome, distinguishing a provider trap from
failure to obtain an outcome. [Checks](Checks.lean) exercises the driver.
[Thms](Thms.lean) relates the published file to the encoder, reference
syntax and the P2 component type, including its module-valued import.

1. [Dictionary.read?](Defs.lean) checks a provider binary and returns a
   certificate identifying its decoded module. It requires no imports,
   successful preparation without a start, and a `word` export with the
   exact Core type `i32 → i32`. `read_iff` characterizes acceptance in both
   directions. The certificate does not require purity or termination.
2. The [direct-wire proof](../../Reference/DirectLift/Init/Thms.lean) shows
   that importing the provider reaches exactly the same ready state as
   embedding it. [Model/Thms](Model/Thms.lean) derives the entire wire,
   typed ABI and host-free store from the dictionary certificate.
   `model_iff` identifies a fresh root instantiation and named call with
   a model of the [direct-lift institution](../../../Institution/DirectLiftTerminal/Thms.lean).
3. `reaches_iff` preserves and reflects every finite Core observation at
   any numeric profile. The observation includes the signed return or trap
   and the final shared store. Uncaught Core exceptions report a component
   trap. `reaches_of_runs` transfers independent finite Forth executions.
4. At any deterministic Core profile, `reaches_iff_of_runs` gives all
   terminal observations from any one guest run. `adequate` gives both
   directions against [ForthLinked.Runs](../../../Execution/ForthLinked/Spec.lean)
   for every program when the word terminates on an invariant and restores
   it on normal return. `satisfies_iff` applies this comparison to any
   sentence about the call and final store. `pure_iff` specializes to a store-preserving word.
   `example_iff` is unconditional for increment and doubling. `closed_iff`
   gives dictionary independence whenever the standalone interpreter does
   not reach digit 7.

These theorems concern one call after fresh instantiation. They do not
classify arbitrary provider divergence, prove session equivalence or verify
Wasmtime. The reference machine checks a root module import by sort and
checks the word type during Core linking. Wasmtime checks the import's
module type at the root. The certificate does not assert that these engines
reject invalid providers in the same way.

```sh
make check CHECK_TARGETS="+Silmaril.Wasm.Component.ForthVM.Linked.Thms +Silmaril.Wasm.Component.ForthVM.Linked.Checks"
lake env leanchecker --fresh Silmaril.Wasm.Component.ForthVM.Linked.Thms
```

Regenerate with `#eval IO.FS.writeBinFile "linked.wasm" Silmaril.Wasm.ForthVMComponent.Linked.bytes`
after importing `Silmaril.Wasm.Component.ForthVM.Linked.Emit`. Recompile
[Artifact](Artifact.lean) after changing the binary, as Lake does not track
`include_bytes` inputs.
