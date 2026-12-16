# Registering imported Forth words

A [resident Forth engine](../README.md) can import providers in dictionary
order and keep their function references in a private Wasm table. Each caller
passes ordinary operands. Neither a pointer to the engine's memory nor the
table itself crosses the provider interface.

[Register.Defs](Defs.lean) emits the Core AST. For `n` function imports, add
one `table n`, one `declarations n`, and a function `initialize n ty` with a
`() → i32` type. Export that function as `initialize` and leave the table
unexported. There is no start function. The raw builders use unsigned indices.
Check the index bounds before building, including space for the local functions.

| Operation | Behavior |
| --- | --- |
| Instantiate | The declarative segment allows `ref.func`. Core drops the segment and leaves all table slots null. |
| `initialize()` | For each slot, store the corresponding import's reference using `ref.func` and `table.set`. Return zero. Repeating this operation leaves the entire store unchanged. |
| `missing i` | Check an in-range slot with `table.get` and `ref.is_null`. A caller can return unavailable (−8) before writing or invoking a provider. |
| `callCode i ty` | After pushing arguments in Wasm order, push the slot and execute `call_indirect`. A raw call traps for a null slot, an out-of-range index, or a failed reference cast. |

## What the proofs establish

- [Preparation](Prepare/Thms.lean) characterizes `Entry.ReadyAfter` in both
  directions for the [module shape](Prepare/Defs.lean). Validation, matching
  imports, the index bound and successful allocation suffice. Every ready
  instance has a fresh table at the previous store's table count and the
  imported addresses in order. Module-local table zero can have a nonzero
  store address.
- [State](State/Thms.lean) tracks null or installed slots in the current
  store. Initialization changes only that table. Subsequent operations that
  preserve it preserve the representation.
- [Core reductions](Thms.lean) prove the exact initializer body and probe,
  and resolve a raw call up to the provider's reference call or a trap.
  [Forced prefixes](Forced/Thms.lean) are finite chains of unique Core
  steps. They can be inserted or removed before any irreducible endpoint.
  The host and numeric profile are arbitrary.
- [Assembly](Assembly/Thms.lean) proves that the optional initializer
  follows the ten standard exports. Its store address is the incoming
  function count plus ten. For the registered extension,
  `ready_initialize_iff` gives the first named call directly from
  `Entry.ReadyAfter`. The argument `ws.length + 10 < 2^32` prevents
  wraparound of this extension's function index.
- [Entry](Entry/Thms.lean) gives the exact post-store and zero result
  of a named initialization at any current store retaining the function
  binding and table invariant. Extra arguments are rejected without
  changing the store.
- [Import casts](Prepare/Cast.lean) follow from actual Core preparation
  even when linking uses function subtyping. For the all-i32
  [word signatures](../Words/README.md), `cast_iff` characterizes the
  runtime check by equality of the input and output counts.
- [Invocation](Invocation/Thms.lean) relates a registered call to the
  actual provider invocation, including its post-store, in both directions.
  `call_exit_iff` splits at the call for every label exit.
  `indirect_iff_direct` compares the two dispatch modes in any continuation
  at irreducible endpoints past the call. Raw null, out-of-bounds and
  mismatched calls trap before entering the provider.

The module shape alone does not prohibit table exports or provider re-entry.
For repeated calls, the enclosing engine must keep the table private and
establish that providers preserve its bindings and memory. A signature check
alone does not establish those properties. `Rep.of_preserves` carries the
table invariant through a provider satisfying `Words.Preserves`. Traps
and throws can retain provider effects. These comparisons concern finite
outcomes and impose no termination or determinism requirement on providers.

## Checks

[Examples](Examples.lean) validates and links two modules. The provider
already has a table and its functions are imported in reverse address order.
The exact nine-call session includes an unavailable word, reinitialization,
failed casts, an out-of-range slot and a provider write that survives a trap.
Missing and mistyped imports are rejected. A separate example has zero words.
The examples check binary round trips and finite execution under the
deterministic host-free profile. The [invocation examples](Invocation/Examples.lean)
apply the general proofs to the same client, including all i32 inputs
after the trapping session. The general reduction theorems concern the
emitted AST.

```sh
r=Silmaril.Wasm.Execution.ForthEngine.Register
make check CHECK_TARGETS="+$r.Assembly.Thms +$r.Invocation.Examples"
for t in Assembly.Thms Invocation.Examples; do lake env leanchecker --fresh "$r.$t"; done
```
