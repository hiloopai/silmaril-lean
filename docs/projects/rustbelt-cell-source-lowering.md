# Rust direct calls to sequential Cell imports

This C4 slice consumes the [merged Rust 2024 v1 AST][syntax] and lowers a
monomorphic free function to an ordered trace in the [sequential RustBelt Cell
model][model]. It is independent of the [mutable-borrow lowering for Stacked
and Tree Borrows][borrows].

## Explicit resolution and typed handle/value signatures

The caller supplies an entry `FnItem`, a `Linkage` (`items : List FnItem`,
`bindings : List Binding`) describing the free functions in scope, and typed
entry `inputs : List Value` in parameter order.

- **Closed type namespace (`ValueType.ofTy`):** only `&Cell<i32>` (`.cellRef`),
  `&i32` (`.sharedRef`), `i32` (`.word`), and `()` (`.unit`) are recognized.
  Explicit lifetimes (`&'a ...`), `&mut`, generic type parameters, and all other
  types are rejected. The caller supplies the Rust name-resolution assumption
  that `Cell` denotes `core::cell::Cell` and `i32` denotes the primitive `i32`.
- **Typed handle and value inputs (`Value`):** reference inputs (`.cellRef h`,
  `.sharedRef h`) carry `RustBelt.Handle` indices into the model's handle table,
  `.word w` carries a full 32-bit `BitVec 32`, and `.unit` is unit.
  `openEntry` requires a monomorphic entry with distinct parameter names,
  matching input arity and `ValueType` sorts, and a return type of `i32` or
  `()` (omitted return type denotes `()`; reference returns are rejected).
- **Explicit call resolution (`Linkage.resolve`):** every call must be a direct
  call to a monomorphic free-function path (parentheses around the callee, call,
  or operand are stripped). Resolution matches by identifier text (`Ident.text`,
  so raw identifiers like `r#put` resolve to `"put"`). Entry parameters shadow
  imports (`shadowedImport`). Otherwise, the name must match a **unique**
  explicit `Binding` in `linkage.bindings` and a **unique** `FnItem` declaration
  in `linkage.items`. Only the matched declaration's monomorphic signature is
  checked (`Signature.matches`); its body is ignored.

| Import contract | Rust signature | Native action |
| --- | --- | --- |
| `get` | `fn(&Cell<i32>) -> i32` | `.get` |
| `set` | `fn(&Cell<i32>, i32) -> ()` | `.set value` |
| `read` | `fn(&i32) -> i32` | `.read` |
| `sharedWrite` | `fn(&i32, i32) -> ()` | `.write value` |

- **Operands and body structure:** operands are bare parameter paths, `()`, or
  nonnegative unsuffixed decimal literals with optional `_` separators and
  value `< 2³¹` (whereas an `i32` entry parameter already carries all 32 bits).
  The entry body admits call statements, empty statements (`;`), and an absent,
  unit, or call tail whose declared result type matches the entry return type.
  Call statements discard their Rust return value, but model replay still
  records one observation per call in execution order.

## Host contract

`Host` models the linked import implementation at the abstract call boundary:

```lean
abbrev Host := RustBelt.State → String → List Value →
  Except RustBelt.Fault (RustBelt.State × RustBelt.Observation)
```

`Plan.runHost` steps through a lowered `Plan` by invoking `host` with each
call's resolved function name and evaluated `Value` arguments. `Host.Agrees host
linkage` is the explicit semantic assumption that for every state and every call
resolved by `linkage.resolve` with well-shaped operands (`binding.primitive.action
args = some action`), `host state binding.name args = RustBelt.step state
action`. That agreement covers the successor state, the observation, and any
fault. The checker does not inspect or prove that Rust wrapper code satisfies
`Host.Agrees`.

## Source rejection versus permission fault

Static source checking (`lower`) and runtime model execution (`Plan.replay` /
`RustBelt.run`) enforce distinct layers:

- **Source rejection (`Except SourceError`):** occurs in `lower` before any
  state transition. It rejects unsupported entries (generic or reference
  return), duplicate parameters (the v1 parser rejects these on source text,
  and `openEntry` also guards hand-built ASTs), entry arity or type mismatches,
  unsupported statements (`let`), non-direct calls or explicit type arguments,
  parameter shadowing, unresolved or ambiguous bindings/declarations, wrong
  import signatures, call arity mismatches, unsupported/unresolved/out-of-range
  operands, wrong argument sorts, and wrong tail result types.
- **Runtime model and permission fault (`Except RustBelt.Fault`):** occurs in
  `Plan.replay` (`RustBelt.run`) after lowering succeeds. Static reference sorts
  (`.cellRef` vs `.sharedRef`) do **not** certify the caller's runtime handle
  table or store slot tags. `RustBelt.step` resolves the handle and slot first
  and then checks operation permissions, so a lowered plan can still fault with
  `unknownHandle`, `missingSlot`, `expectedCell`, `expectedOrdinary`, or
  `writeThroughShared`. Replay executes left to right, stops at the first fault,
  and drops prefix observations on failure.

## Examples: alias result and ordinary shared write fault

### Aliased `Cell<i32>` update and ordinary word preservation

With `put ↦ set`, `peek ↦ get`, and `read_word ↦ read`:

```rust
fn put(c: &Cell<i32>, n: i32) { impl_set(c, n) }
fn peek(c: &Cell<i32>) -> i32 { impl_get(c) }
fn read_word(w: &i32) -> i32 { *w }

fn test(left: &Cell<i32>, right: &Cell<i32>, word: &i32) -> i32 {
    peek(right); ; (r#put)((left), 2_0); read_word(word); peek(right)
}
```

In `Checks.lean`, the initial state has `handles = [1, 0, 1]` and
`slots = [.ordinary 19, .cell 0]`, with entry inputs
`left = .cellRef 0`, `right = .cellRef 2`, and `word = .sharedRef 1`:

1. Handles `0` (`left`) and `2` (`right`) both map to location `1` (`.cell 0`),
   aliasing the same cell; handle `1` (`word`) maps to location `0`
   (`.ordinary 19`).
2. `peek(right);` emits `⟨2, .get⟩` and observes `.value 0` (discarded in Rust,
   retained in the replay trace); `;` emits nothing.
3. `(r#put)((left), 2_0);` resolves `r#put` to `"put"`, emits `⟨0, .set 20⟩`,
   updates location `1` to `.cell 20`, and observes `.unit`.
4. `read_word(word);` emits `⟨1, .read⟩` and observes `.value 19`.
5. `peek(right)` emits `⟨2, .get⟩` and reads back `.value 20` through the
   aliased handle `right`.

Replay succeeds with final state `⟨[1, 0, 1], [.ordinary 19, .cell 20]⟩` and
observations `[.value 0, .unit, .value 19, .value 20]`: the cell holds `20` and
the ordinary shared word remains `19`. In standalone Rust (edition 2024), the
surrounding harness can import `core::cell::Cell` and define `impl_set` /
`impl_get` via the [standard `Cell` API][cell-api].

### Ordinary shared write fault

The `sharedWrite` primitive models an attempted write through an ordinary shared
reference for permission testing; it does not claim safe Rust provides a shared
write implementation. In `Checks.lean`, binding `try_write ↦ sharedWrite` with
declaration `fn try_write(w: &i32, n: i32) { test_write(w, n) }` lets source
lowering admit:

```rust
fn test(c: &Cell<i32>, w: &i32, bad: &Cell<i32>) {
    put(c, 20); try_write(w, 20); peek(bad);
}
```

Lowering produces `[⟨0, .set 20⟩, ⟨1, .write 20⟩, ⟨7, .get⟩]`. During replay on
the same initial state, `put(c, 20)` succeeds first, then `try_write(w, 20)`
resolves handle `1` to location `0` (`.ordinary 19`) and faults with
`RustBelt.Fault.writeThroughShared 1`. Replay stops at that first fault without
reaching `peek(bad)` (which would fault with `unknownHandle 7`) and drops the
prefix observation from `put(c, 20)`.

## Theorems and replay preservation guarantees

- [`lower`][lower] returns either a `SourceError` or a `Plan` paired with a
  syntax-directed `Lowers` derivation preserving each call's source `Span`.
- [`action_has_signature`][thms] proves that every emitted `Primitive.action`
  has evaluated operand sorts matching `primitive.signature.params`.
- [`runHost_eq_replay`][thms] proves that for every `Lowers` derivation,
  initial `RustBelt.State`, and `host` satisfying `Host.Agrees host linkage`,
  `Plan.runHost host state plan = plan.replay state`. Host execution and native
  replay agree identically on either `(final, observations)` or the first
  `RustBelt.Fault`.
- [`replay_preserves_ordinary` and `runHost_preserves_ordinary`][thms] prove
  that whenever `plan.replay initial` (or `Plan.runHost host initial plan`
  under `Host.Agrees`) succeeds with `.ok (final, observations)`,
  `final.ordinaryWord location = initial.ordinaryWord location` at every store
  location: ordinary shared words are never modified, overwritten, or created
  by an admitted trace.

Preservation is conditional on successful replay (or host execution) and on
`Host.Agrees`. It does not guarantee that a statically checked program is free
of runtime handle/slot/permission faults, nor does it verify that an external
Rust implementation satisfies `Host.Agrees`.

## Scope and exclusions

This increment covers a finite sequential trace at the declared import boundary
only. The following are explicitly outside its scope:

- **Wrapper bodies:** `Linkage.resolve` checks only declared signatures; bodies
  of imported wrappers (e.g. `impl_set`, `impl_get`, `*w`) are neither lowered
  nor verified.
- **Method dispatch:** inherent and trait method calls (e.g. `c.get()`,
  `c.set(20)`), closures, function pointers, and dynamic dispatch are excluded
  (method calls are outside the v1 AST).
- **General Rust typing and lifetimes:** lifetimes, `&mut`, generics, borrow
  checking, `Copy`/`Sync` bounds, and full Rust module/path resolution are
  excluded.
- **MIR:** lowering goes directly from the v1 source AST to sequential
  `RustBelt.Action` traces without MIR or Miri equivalence.
- **RVSDG and typed-import institution:** connecting resolved calls to the
  [typed-import institution](rvsdg/semantics/rvsdg-import-institution.md) and
  [RVSDG action scripts](rvsdg/semantics/rvsdg-action-script.md) is separate
  C4 follow-up work.
- **RustBelt paper / Iris adequacy:** there is no formal connection here to
  RustBelt's Iris model, `λRust`, or concurrency (`!Sync` is assumed by
  sequential execution).

## Checks

```sh
targets='+Silmaril.Languages.Rust.CellLowering.Checks +Silmaril.Languages.Rust.Frontend.Checks +Silmaril.Languages.Rust.Syntax.Checks +Silmaril.Languages.Rust.Grammar.Checks +Silmaril.Semantics.Rust.RustBelt.Tests'
lake build --wfail $targets
make check CHECK_TARGETS="$targets"
for module in \
  Silmaril.Languages.Rust.CellLowering.{Defs,Lower,Thms,Checks} \
  Silmaril.Proofs.Languages.Rust.CellLowering.Replay
do
  SILMARIL_REPLAY_MODULE="$module" lake env lean -DwarningAsError=true \
    tools/compiler-explorer/Replay.lean || exit
done
```

`Checks.lean` runs 34 `#guard` fixtures (33 source-text fixtures through the v1
frontend and checker plus 1 hand-built AST check for `openEntry`'s
`duplicateParameter` guard), covering aliased `Cell` updates, exact call spans,
all five `RustBelt.Fault` cases, and all 19 `ErrorCode` source rejections. The
kernel replay checks the declarations of each new module.

[syntax]: https://github.com/hiloopai/silmaril-lean/pull/5715
[model]: https://github.com/hiloopai/silmaril-lean/pull/5646
[borrows]: https://github.com/hiloopai/silmaril-lean/pull/5754
[cell-api]: https://doc.rust-lang.org/1.85.0/core/cell/struct.Cell.html
[defs]: ../../Silmaril/Languages/Rust/CellLowering/Defs.lean
[lower]: ../../Silmaril/Languages/Rust/CellLowering/Lower.lean
[thms]: ../../Silmaril/Languages/Rust/CellLowering/Thms.lean
