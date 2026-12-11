# Wasm integer programs in Forsp

`Silmaril.Wasm.Execution.ForspWasm` compiles straight-line
[Core 3.0 instructions](../../Silmaril/Wasm/Instructions.lean) to lists of
objects for the [Forsp machine](../../Silmaril/Calculi/Forsp/Machine.lean).
Every accepted program reaches a matching result in both machines. Under the
host-free deterministic Core profile the Forsp result identifies the unique
reachable Core normal form.

## Run and check

With Git, [elan](https://github.com/leanprover/elan) and the repository's
pinned dependencies, run the following from a checkout.

```sh
lake build --wfail +Silmaril.Wasm.Execution.ForspWasm.Thms +Silmaril.Wasm.Execution.ForspWasm.Examples
```

The [definitions](../../Silmaril/Wasm/Execution/ForspWasm/Defs.lean) include
`execute?` for running an expression. Save this example in `Demo.lean`
and run `lake env lean Demo.lean`.

```lean
module
meta import Silmaril.Wasm.Execution.ForspWasm.Defs

open Silmaril.Wasm.Execution.ForspWasm

#eval match execute? (⟨{}, {}⟩ : World Unit) []
    [.intConst .i32 7, .intConst .i32 2, .intBinOp .i32 .sub] with
  | some (.done st) => some st.stack
  | _ => none
```

The stack contains one i32 with bits 5.
[Executable checks](../../Silmaril/Wasm/Execution/ForspWasm/Examples.lean)
also exercise mixed widths, wraparound, shift counts, signed division and
remainder, rejection, and unaligned and out-of-bounds loads.

## Accepted instructions

| Core instruction | Forsp instruction | Required operands, top first |
| --- | --- | --- |
| `intConst t bits` | Literal `.data ⟨t, bits⟩` | None |
| `intBinOp t op` | Symbol for `.bin t op` | Right, left, both of width `t` |
| `intLoad t none mem arg` | Symbol for `.load t mem arg` | Address of the resolved memory's declared width |

Both integer widths and every [integer binary operator](../../Silmaril/Wasm/Numerics/Integer.lean)
are supported. Each instruction pushes one word on success. A word contains an
`IntType` and a `BitVec` of exactly that width. Signedness belongs to the
operator. The handler calls `Numerics.intBinOp` with the left operand first.
`binary_correct` relates this call to a `Core.NumericStep` in that order.
For example, adding 1 to 0xffffffff gives zero at i32 and 0x100000000 at i64.

`compile?` checks the whole `Wasm.Expr` against a top-first input type list.
It returns the emitted objects and output types, or `none` for unsupported
instructions, underflow, width mismatch or unresolved memory. Supplying
`fun _ => none` as the memory context selects the pure fragment.
`execute?` uses the actual memory context and returns `none` only for
compile-time rejection. It preserves the full Forsp result on acceptance.

The target uses a **custom primitive profile**. `none` is the reserved quote
name. Each primitive `p` has its own name `some p`. `install` prepends
bindings to an arbitrary base environment so that a conflicting base binding
cannot intercept a compiled operation. Forsp resolves the symbol and then
applies its primitive. The reference C interpreter's `prim_sub` also pops
the right operand first, but its numeric payload is a signed `int64_t`.
The bridge supplies Wasm's widths, modular arithmetic and trap behavior
through the handler. The proof concerns this profile and installed
environment. It makes no claim about executing the code in the C interpreter.

## Proofs and observations

See the [theorem statements](../../Silmaril/Wasm/Execution/ForspWasm/Thms.lean)
and [simulation proof](../../Silmaril/Proofs/Wasm/Execution/ForspWasm/Simulation.lean).

- `compile_roundtrip` recovers the exact source expression by decoding the
  emitted objects. `compile_pure` transports a successful pure compilation
  to any memory context.
- `compile_correct` gives one outcome and an exact [Forsp run](../../Silmaril/Calculi/Forsp/Spec.lean)
  of length `n ≤ 2 * e.length + 1`. The runner returns that outcome for
  every fuel budget at least `n`. For **every** Core profile and host,
  [Core.Steps](../../Silmaril/Wasm/Execution/Core/Step.lean) reaches its
  encoding from the original expression and operands. Constants already
  count as Core values. Binary and load reductions lift across the preceding
  values and remaining code. The two machines need different step counts.
- On success, the entire stack has the predicted types. Core lists values
  bottom first, Forsp top first. On a trap, Core reduces to `[.trap]`.
  Forsp stops with an empty operand stack and a primitive fault distinguishing
  division by zero, signed division overflow and out-of-bounds access. Core
  does not expose this diagnostic. Both outcomes retain the store, frame
  and installed Forsp environment.
- `normal_form_iff` uses the Core diamond property. For any grow oracle,
  with the deterministic profile and no host steps, a configuration is a
  reachable normal form **if and only if** it encodes the result of
  `execute?`. The all-profile theorem only asserts reachability.

These are execution results on raw instructions. They require no module
validation premise and establish no binary decoding, validation, or
equivalence to an external engine. Alignment hints and offset validity are
outside the compiler's checks. There is no control flow or host call in
the fragment.

## Memory, tables and GC

`World H` holds the Core store and current frame. An integer address is a
stack value. The frame maps the instruction's memory index to a store
address, so two module indices may designate the same memory. Only the
address type is needed to compile. The handler looks up the bytes when it runs.

An ordinary Forsp data value could hold an immutable byte snapshot. Passing
it on the stack would add an operand to each load. With writes, a duplicated
value or captured binding could retain stale bytes. Keeping memory in the
world preserves the Wasm stack effect and gives aliases a single location
for future updates.

`load_correct` pairs the handler's reply with a
[Core.MemoryStep](../../Silmaril/Wasm/Execution/Core/Step/Memory.lean) for
any successful lookup, address, offset and result width. Address width and
result width can differ. `load_trap_iff` proves that the access traps exactly
when `unsignedAddress + offset + width / 8 > byteLength`, computed in
natural numbers. [Memory.load](../../Silmaril/Wasm/Execution/Memory.lean)
decodes little-endian bytes. The examples use a small raw byte array to make
the last valid window visible. They do not model module instantiation.

**Possible extensions.** Stores would update the resolved memory in the world
so all aliases see the write. Growth would also need the profile's resource
policy. Tables would hold typed references in the shared store. An indirect
call would need a bounds check on the entry index, a non-null function
reference and a compatible dynamic function type. An `i31` reference could
be an immediate value. For mutable GC structs and arrays, stack values could
carry tagged store addresses. Fields and dynamic types would live in the
world. Copying a Forsp pair tree in place of a reference would lose shared
updates and could not represent cyclic objects directly. A moving collector
would need a relation preserving identity across relocation, including
references in captured environments. Packed loads, mutation, growth,
tables and GC are unimplemented.

## References

The proofs use Silmaril's Core rules and Forsp semantics. The following
public sources describe the instruction conventions and language design.

| Source and location | SHA-256 of linked source bytes |
| --- | --- |
| xorvoid, [*Forsp: A Forth+Lisp Hybrid Lambda Calculus Language*](https://xorvoid.com/forsp.html), “Computation” and “Application” | `8be3544cf5c15412c75950050b911b35a3cc250f9e5fb95a2cd4d6940fbd8548` |
| xorvoid, [`forsp.c`](https://github.com/xorvoid/forsp/blob/0c2a5c3eb5029b262b2696f89cc5f5bd9a8910e3/forsp.c#L452-L522), `compute`, `eval`, `prim_sub` | `cc8171612ec91919aff614d3c75b812ca88f00a19f40b0b67bcf3036b898e614` |
| xorvoid, [`examples/forsp.fp`](https://github.com/xorvoid/forsp/blob/0c2a5c3eb5029b262b2696f89cc5f5bd9a8910e3/examples/forsp.fp#L37-L78), `compute`, `eval`, initial bindings | `f32be62d31293e99699f4dfb031dac9da2fa54f0049d9bc7094a3d7ec150306e` |
| WebAssembly Core 3.0, [scalar numerics](https://github.com/WebAssembly/spec/blob/608711107b7f1edb13efd57b7d79b49477462d36/specification/wasm-3.0/3.1-numerics.scalar.spectec#L388-L399), integer binary operators | `daf9177f35111e3acc50d2e76c7563c02aab0511440470ef12402c9c8425809b` |
| WebAssembly Core 3.0, [instruction execution](https://github.com/WebAssembly/spec/blob/608711107b7f1edb13efd57b7d79b49477462d36/specification/wasm-3.0/4.3-execution.instructions.spectec), `ctxt-instrs`, `trap-instrs`, `load-num-*`, `binop-*` | `2d00920d82e2c0b26bb5b3a29e3db65bbcd014f4d843bab28c6cc6853515636b` |
