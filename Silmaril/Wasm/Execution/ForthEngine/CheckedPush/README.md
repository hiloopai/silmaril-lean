# Verifying a stack push from Core bytes

This standalone example uses the [resident Forth layout](../README.md).
It demonstrates how to get **both directions of execution**, including a
trap and the store available to the next call, from one total Hoare proof.

## Contract

The [93-byte module](Defs.lean) exports memory and `push(limit, value)`.
All arguments and status results are i32. Read the depth `d` at byte 4 as
unsigned. The [specification](Spec.lean) uses the natural address
`a = 16 × (d + 1) + 8` and applies the following rules in order.

| Condition | Reply | Store |
| --- | --- | --- |
| `d ≥ limit` | −4, data limit | Unchanged |
| `a + 4 > memory size in bytes` | Core trap | Unchanged |
| Otherwise | 0 | Write `value` at `a`, then `d + 1` at byte 4 |

For example, at depth 4,095 on one page, limit 4,095 returns −4 and
limit 4,096 traps. Both leave the next caller at depth 4,095. A trap
preserves the store here because the **first** write fails. Wasm does
not roll back earlier writes.

The single-call laws require the installed function and signature, a
binding for memory 0 with at least eight bytes, and `limit ≤ 2²⁸ − 1`
unsigned. On the accepted path the i32 multiply and increment cannot
wrap. There is no initial depth or physical capacity assumption beyond
the readable header. `pushed_spec` gives read-back and preservation of
every disjoint four-byte word.

This example has no imports, start function, or internal memory growth.
The engine's [`push(x)`](../Step/Defs.lean) uses a configured limit,
private memory and a [space check](../Room/Defs.lean) with an allocation
status. The example's theorems apply to its own code and interface.

## Proof and checks

The [public theorems](Thms.lean) connect four stages.

1. `decode_eq` and `encodes` tie the bytes to the precise Core module.
   `valid`, `instantiate`, `start_eq` and `loaded` establish typing, the
   initial store and checked startup.
2. The [body proof](../../../../Proofs/Wasm/Execution/ForthEngine/CheckedPush/Body.lean)
   separates the guard, writes and selected arm. Word rules handle
   arithmetic and memory. The main obligations are the address equality,
   bounds for each write, and the memory binding after the first write.
3. [Total correctness rules](../../Core/Inversion/Structured/Total/Thms.lean)
   turn the body contract into `total`, `not_diverges` and `invoke_iff`.
   An arbitrary total postcondition supplies one Core witness. A
   singleton postcondition also identifies every stopped result.
4. The [module proof](../../../../Proofs/Wasm/Execution/ForthEngine/CheckedPush/Module.lean)
   uses [`Session.Exact`](../Session/Thms.lean) to obtain `runs_iff` for
   any finite list of bounded requests, with no intervening external
   writes or growth. It compares the full reply list and final store.
   [Runner adequacy](../Session/Adequacy.lean) gives `checked_iff` and
   `checked_total` for any growth oracle and some sufficient common
   per-call fuel. No particular fuel bound is asserted for that list.

The [executable checks](../../../../Proofs/Wasm/Execution/ForthEngine/CheckedPush/Examples.lean)
decode the same bytes, seed two depths and issue named requests on each
instance, including one after a trap. Run from the repository root.

```sh
make check CHECK_TARGETS='+Silmaril.Proofs.Wasm.Execution.ForthEngine.CheckedPush.Examples'
lake env leanchecker --fresh Silmaril.Proofs.Wasm.Execution.ForthEngine.CheckedPush.Examples
```

## Choosing a proof method

For a memory-backed interpreter, build small [Core expressions](../Step/Operand.lean)
and prove contracts for the emitted instructions. Check exact decoder
equality for the assembled [module](../Module/README.md). Validation
establishes typing. The contracts establish behavior. This also allows
an external compiler to propose bytes without trusting its translation.
[`WatCert`](../../../JcoTool/WatCert/Thms.lean) connects accepted WAT
and bytes to the same module. A [`CheckedPass`](../../../Binaryen/PassAPI/Checked.lean)
requires a proof that its checker preserves a chosen relation. To accept
a different instruction sequence, the relation must cover the observable
results and store changes of interest.

| Method | Coverage and obligations |
| --- | --- |
| [Wasm λSSA](../../../SSA/Fragment/Defs.lean) | [Out of SSA](../../../SSA/OutOfSSA/Thms.lean) and [`compileCore_spec`](../../../SSA/CoreCert/Thms.lean) give exact behaviors, including divergence, for accepted integer code. This is useful for arithmetic with structured branches. The fragment has no linear memory, tables or calls. The [MLIR WasmSSA bridge](../../../SSA/MLIR/WasmSSA/Execution/Thms.lean) gives store-preserving integer code. Neither covers this push. |
| [`Logic.VC`](../../../Logic/VC/Defs.lean) | Handles structured control, direct calls with contracts and in-bounds integer memory accesses. [`VCTotal`](../../../Logic/VCTotal/Thms.lean) supports cuts and loop-free total proofs. A failed store, grow or indirect call gives no `exec1` successor for the generator. |
| [`Auto.VCGen2`](../../../Auto/VCGen2/Thms.lean) | Names intermediate values and memories, generates bounds conditions for memory 0 and supports loop variants. On this body it generates five bounds obligations and two arm postconditions. Its function contract excludes traps and throws. Growth and indirect calls are outside the fragment. |
| [`Logic.Words`](../../../Logic/Words/Thms.lean) and [`Wp`](../../../Logic/Instr/Thms.lean) | Compose total or partial rules directly on the body. `Wp.intStore_oob` covers the trapping path. `Wp.memoryGrow` requires continuations for every permitted success and refusal. `Wp.callIndirect` reduces to table lookup, reference cast and call. |
| [`Cfg.Region`](../../../Cfg/Region/Thms.lean) | Big-step rules for structured Core, with `run_append_iff`, finite adequacy and a separate divergence theorem. Memory instructions use their own Core reductions. For indirect calls, the proofs require a sound and complete call relation with guards at reachable sites. |
| [Core inversion](../../Core/Inversion/Structured/Thms.lean) | `if_seq_inv` splits a stopped run under a lower stack and arbitrary suffix when the chosen arm can only stop with values. Counted versions leave fewer steps for induction. Use [call inversion](../../Core/Entry/Invocation/Thms.lean) to retain the callee's post-store, including abrupt exits. |

For [allocation](../Room/Thms.lean) and [registered calls](../Register/Thms.lean),
an allowed outcome may depend on the growth profile, table entry, matching
type or provider. Prove a witness for each promised choice and invert Core
runs to exclude extra choices. For a [driver loop](../Run/README.md), a
variant can prove termination under a budget. An unbounded driver also
needs a separate argument about infinite execution.
