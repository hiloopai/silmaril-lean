# Wax decompiler (Wasm → Wax)

This project formalizes a decompiler from WebAssembly to
[Wax](https://tarides.com/blog/2026-11-26-wax/) as executable Lean. It accepts a module as
abstract syntax (`Silmaril.Wasm.Module`) or as bytes, and produces a Wax AST and Wax text
that the full Wax parser reads back. The reference is
[ocsigen/wax `v0.3.0`](https://github.com/ocsigen/wax/tree/v0.3.0), commit
`a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`. Upstream's decompiler is
`src/lib-conversion/from_wasm.ml`, with `sink_let.ml` and `recover_match.ml`, and its printer
is `src/lib-wax/output.ml`. Its own account of round trips is
`docs/src/correspondence/round_trip.md`.

The named Wax fragment (`Silmaril.Wasm.Wax.*`, see [Wax](wasm-wax.md)) is a separate development.
The full-language modules are split between owners:

- Other lanes own `Silmaril.Wasm.Wax.Full.{Syntax,Lex,Parse,Elab,Compile,Theory}`.
- This project owns `Silmaril.Wasm.Wax.Full.{Decompile,Render}` and the decompiler-specific proofs.

## Status

| Stage | Module | State |
| --- | --- | --- |
| Input: certified decoding and validation | `Silmaril.Wasm.Wax.Full.Decompile.Input` | landed |
| Stack-to-tree recovery (Wasm side, lossless) | `Silmaril.Wasm.Wax.Full.Decompile.Fold` | next |
| Feature domain and target normalization | `Silmaril.Wasm.Wax.Full.Decompile.Domain` | planned |
| Name section reader, name allocation | `Silmaril.Wasm.Wax.Full.Decompile.Names` | planned |
| Conversion to the full Wax AST | `Silmaril.Wasm.Wax.Full.Decompile` | waits for the full AST |
| Rendering, parse ∘ render | `Silmaril.Wasm.Wax.Full.Render` | waits for the full AST and parser |
| Round-trip theorems | `Silmaril.Wasm.Wax.Full.Decompile.RoundTrip` | waits for the full lowerer |

## Input stage

`Input.ofModule` and `Input.ofBytes` define what the decompiler accepts. Their errors are separate:

- **`undecodable d`.** The repository's Core 3.0 decoder (`Binary.Core.Decode.decodeModule`) rejected
  the bytes. That decoder is proved sound but not complete. So this error covers malformed
  bytes, and also valid binaries that use something the decoder does not read. It does not
  claim the bytes are malformed.
- **`invalid`.** The bytes encode a module, and that module is not valid. This is exact,
  because `validate?` is sound and complete.

If `ofBytes` succeeds, the module is the one the bytes encode. It is unique, because the
binary grammar is functional. The result also carries the module type and the typing
derivation. Validation is required for both input forms. Upstream, by default, trusts
binary input (`src/bin/main.ml`, near the `validate` policy).

### What the target decoder and AST do not cover

`Wasm.Module` and its decoder lack some things upstream Wax 0.3.0 accepts:

- **Names and other custom sections.** The decoder checks custom-section framing and then
  discards the content. Names therefore need a separate reader for the `name` section.
  Upstream reads its subsections 0–11.
- **Exact reference types and custom descriptors** (Wax `&!t`, descriptor clauses).
  Upstream gates these behind a feature.
- **Stack switching:** continuation types and their instructions.
- **Threads:** shared memories and atomics. They have separate extension decoders, with a
  different module type.
- **Wide arithmetic**, and the branch-hint and compilation-hint proposals (`metadata.code.*`).
- **Compact import sections** (separate decoder) and **legacy exceptions** (separate decoder).
  Upstream rejects legacy `delegate`/`rethrow`.

A module using any of these is `undecodable` through `ofBytes`. Through `ofModule` it
cannot be built at all. The rest of Core 3.0, including GC, typed function references,
`try_table`, tail calls, memory64, multiple memories, SIMD and relaxed SIMD, is in
`Wasm.Module`, so it is in scope.

## How upstream recovers expressions (summary)

- **The stack model.** `from_wasm.ml` keeps a symbolic stack of Wax nodes. Each node is
  tagged with its arity.
- **Operands are popped only while contiguous.** A pop succeeds only if the top entry is a
  single value; otherwise it becomes a Wax hole `_`. A hole takes an earlier value left
  on the operand stack, in left-to-right order. So evaluation order is preserved by
  construction.
- **No spilling.** Upstream never introduces `let` temporaries. A value stuck behind a
  statement stays an `e;` statement, and a later hole consumes it.
- **Dead code** after `unreachable`, `br`, `return` or `throw` is kept as it is. Pops past
  the polymorphic point become holes.
- **Pinning casts.** Typed holes `(_ as t)` and cast "pins" make each opcode come back on
  recompilation.
- **Validation.** Upstream does not validate its input before converting. An unresolved
  index aborts, and other invalid input is left to the Wax type checker.

Upstream claims that the opcode stream round-trips exactly, dead code included, apart from
seven listed divergences:

1. local order and names;
2. `eq; eqz` fused to `ne`;
3. flat cast chains turned into `match`;
4. redundant `ref.cast` erased;
5. the typed-`select` immediate;
6. shared spellings: `extend32_s`, `load32_u`, the call family, negation of a float
   literal, and an empty `else`;
7. more precise types.

Upstream calls these "semantically inert", but checks them only by fuzzing (opcode
histograms) and by re-validation. It proves none of them.

## Loss policy and round-trip claims

This development keeps these levels of claim distinct:

1. **Validation.** The output (or the recompiled module) is valid.
2. **Exact representation.** The value is equal to the input in `Wasm.Module`.
3. **Normalized equality.** The output is equal to the input after a normalization that is
   stated as a Lean function and proved idempotent and validity-preserving.
4. **Behaviour.** Equivalence under a Wasm semantics. No such claim is made without a proof.

The intended results are:

- **Wasm side.** Stack-to-tree recovery has an exact constructive inverse on every
  instruction sequence, valid or not: `flatten (fold e) = e`. Like upstream, it inlines only
  contiguous operands and leaves the rest to holes, so dead code and polymorphic stacks are
  covered.
- **`Module → Wax → Module`.** For valid modules, recompiling with the full lowerer gives back
  `N m`, where `N` is a stated target normalization. Each component of `N` corresponds to
  one of upstream's divergences that Wax's syntax forces. The default is the *faithful*
  mode: no `ne` fusion, no `match` recovery, and casts kept.
- **`bytes → Wax → bytes`.** Equality is on the decoded module, never on the bytes.
  Non-minimal LEB128 encodings, section framing and custom sections are not retained. The
  certified encoder gives back bytes that decode to the normalized module.
- **`Wax → Wasm → Wax`.** This is stated on a defined canonical domain, the image of the
  decompiler, or as an image or normalization law. Source spelling, layout and comments
  are not retained.
- **Names.** Generated names are a function of indices. When a name section is read,
  injectivity and the absence of keyword clashes are proved. Module equality never depends
  on names.
