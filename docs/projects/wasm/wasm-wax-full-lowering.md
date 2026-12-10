# Wax full lowering: target integration

This track lowers the whole of [Wax](https://ocsigen.org/wax/) 0.3.0 to WebAssembly binary and
text. Wax was announced in
[Wax: A User-Friendly Syntax for WebAssembly](https://tarides.com/blog/2026-11-26-wax/)
(Tarides, 26 November 2026). The reference implementation is
[ocsigen/wax](https://github.com/ocsigen/wax), pinned at commit
`a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047` (release `v0.3.0`, Apache-2.0).

The modules live under `Silmaril/Wasm/Wax/Full/{Elab,Compile}/`. The full surface grammar
(`Full/{Syntax,Lex,Parse}`) is a separate track. The named fragment in
`Silmaril/Wasm/Wax/{Syntax,Lex,Parse,Elab,Compile}` (pull request #7679) is also separate.
This track neither edits nor imports either of them.

## Upstream pipeline

Upstream compiles Wax in three steps. Its OCaml source paths are the reference for each Lean
module:

1. `src/lib-wax/typing.ml` type-checks and elaborates the Wax AST.
2. `src/lib-conversion/to_wasm.ml` lowers it to the **text** instance of the Wasm AST
   (`src/lib-wasm/ast.mli`, module `Text`), which has symbolic indices.
3. That AST is emitted in two ways:
   - as WAT, by `src/lib-wasm/output.ml`;
   - as a binary, through `src/lib-wasm/text_to_binary.ml`, which resolves names and expands
     aliases into the **binary** instance (`Binary`), then `src/lib-wasm/wasm_output.ml`.

Both emitted formats are therefore produced by Lean code, as upstream does. Neither is
produced by calling an external tool.

## Implemented

| Module | Contents | Upstream |
| --- | --- | --- |
| `Full.Compile.Target.Types.Defs` | Type family, parametric in the index and alias type. Covers `cont`/`nocont`, `exact`, `descriptor`/`describes`, shared and custom-page-size limits, memory64. | `ast.mli` `Make_types`, `limits` |
| `Full.Compile.Target.Instr.Defs` | The instruction syntax, parametric in a `Spelling` (functor argument `X`); `Spelling.binary` is `Ast.Binary`. All operator families. | `ast.mli` `Make_instructions` |
| `Full.Compile.Target.Atomics.{Defs,Thms}` | The threads opcode table and mnemonics. Proved: 66 entries, opcodes and operations each pairwise distinct, `ofOpcode?`/`opcode?` inverse on the table, distinct mnemonics. | `atomics.ml` |
| `Full.Compile.Binary.Leb.{Defs,Thms}` | LEB128 writers with `u32`/`u64`/`sN` range checks. Proved: `ulebValue (uleb n) = n`, `slebValue (sleb i) = i`. | `wasm_output.ml` `Encoder.uint`/`sint` |
| `Full.Compile.Binary.Encode.Defs` | Type and instruction encoder. It collects hints with their opcode offsets. | `wasm_output.ml` `Encoder` |
| `Full.Compile.Target.Module.Defs` | The binary module. Covers import groups (compact import section), exact function imports, element and data modes, code with compilation priority, the extended `name` maps, and `target_features`. | `ast.mli` `Binary` |
| `Full.Compile.Binary.Module.Defs` | Module writer. Covers: section order and the data count; `shared_type_groups`; the element-segment flag choice; local coalescing; the four `metadata.code.*` sections with body-relative offsets; `target_features`; the `name` section (sorted, duplicate indices rejected). | `wasm_output.ml` `module_`, `hints.ml` payloads |
| `Full.Compile.Binary.Tests` | Golden function bodies from the reference compiler for nine feature families, plus twelve rejected encodings. | — |
| `Full.Compile.Binary.ModuleTests` | The whole binary of `module.wat`, byte for byte against the reference compiler. | — |

### Deliberate differences from upstream

- **Errors instead of crashes or clamping.** Upstream sometimes crashes (`assert false`,
  `failwith`) or silently writes a malformed value (a non-power-of-two `align` becomes 0). In
  those cases the encoder returns an error instead. This covers:
  - instructions that are representable but do not exist;
  - out-of-range lane indices;
  - indices or offsets that do not fit their wire field;
  - `v128` immediates that are not 16 bytes.
- **Hints are a wrapper node.** Upstream stores hints in a record field; here they are a
  `hinted` wrapper node. The recorded offset is the same.
- **Immediates use text order.** `memoryInit` and `tableInit` keep their immediates in text
  order in both instances. Upstream's binary instance swaps them; here the encoder writes the
  wire order.
- **Indices use the signed writer, as upstream does.** Upstream writes some indices with its
  signed writer: function types, export and start indices, tag and import type indices. The
  writer here does the same, which keeps byte equality with the reference. For an index in
  `[64, 128)` this gives a valid two-byte `u32`.
- **Not modelled.** Source maps, and the `coalesce_imports` path for binary input, which Wax
  compilation does not use.

### Evidence

`tests/wax-full/encode/golden.py` reproduces the golden bytes:

```sh
python3 -I tests/wax-full/encode/golden.py path/to/wax-linux-x86_64 path/to/wasm-tools \
  tests/wax-full/encode/families.wat
python3 -I tests/wax-full/encode/golden.py path/to/wax-linux-x86_64 path/to/wasm-tools \
  tests/wax-full/encode/module.wat --module
lake build --wfail Silmaril.Wasm.Wax.Full.Compile.Binary.Tests \
  Silmaril.Wasm.Wax.Full.Compile.Binary.ModuleTests \
  Silmaril.Wasm.Wax.Full.Compile.Binary.Leb.Thms Silmaril.Wasm.Wax.Full.Compile.Target.Atomics.Thms
```

What the script does:

1. Compiles `families.wat` with the `v0.3.0` release binary `wax-linux-x86_64`, using
   `-X custom-descriptors --validate`. The binary's SHA-256 is checked against the release's
   `SHA256SUMS`.
   With `--module`, it also passes `-X compact-import-section`.
2. Validates the result with `wasm-tools validate --features all` (1.264.0; older releases
   reject the compact import section).
3. Prints each function body, or with `--module` the whole binary.

Branch-hint offsets in the binary count from the start of the function body, including the
locals vector. The tests check that convention.

## Target module shape (T2, shared contract)

All four tracks use the same target IR:
- lowering (Wax → target);
- extension validation (T5);
- the extended-target byte reader;
- decompilation (bytes → Wax).

`Target.Output` has three separate parts:

| Part | Type | Contents | Affects validation or execution |
| --- | --- | --- | --- |
| Semantic payload | `Target.Module` | The type section with its recursion groups. Imports as a flat list, in index order. Every index space and segment. Code as locals plus a **hint-free** body. | yes |
| Metadata | `Target.Metadata` | The `name` maps; `target_features` entries; per defined function, hints keyed by **instruction ordinal** (pre-order position, `Target.Walk`) and the compilation priority | no |
| Encoding | `Target.Encoding` | The grouping of the import list under the compact-import-section proposal; whether label names are written | no; it changes bytes only |

Upstream (`Ast.Binary`) mixes the three:
- import groups are entries of the import list;
- hints sit on instruction records, keyed by byte offset in the binary;
- names sit in annotated type arrays.

Here, ordinals stand in for byte offsets, and `Target.Join` (`attachHints`/`detachHints`)
converts between metadata hints and instruction-level `hinted` nodes. The writer rejects a
payload that contains `hinted` nodes, a hint whose ordinal is past the end of its body, and
an import group whose imports do not share their module (or description).

**Feature flags.** `Target.Proposals` computes, from the payload alone, which post-3.0
proposals a module uses: threads, stack switching, wide arithmetic, custom descriptors,
custom page sizes, legacy exceptions. A module with none is in the Core 3.0 + SIMD subset
that the certified stack can carry (T7). The language options of the reference compiler
(`-X`) are the AST track's `Full.Options.Feature`. Of those:
- `custom-descriptors` maps to `TargetCheck.proposals`;
- `compact-import-section` maps to `Encoding.importGroups`.

| Module | Interface |
| --- | --- |
| `Full.Compile.Target.{Types,Instr}.Defs` | Target types and instructions. The binary instance is `Spelling.binary`; the text instance is `Spelling.text` (`Target.Text.Defs`). |
| `Full.Compile.Target.Module.Defs` | `Module`, `Metadata`, `Encoding`, `Output` |
| `Full.Compile.Target.TextModule.Defs` | The text-instance module (`Ast.Text.modulefield`). T8 produces it, T3 resolves it to `Output`, and T4 prints it. Hints stay on instructions there, as WAT annotations do. |
| `Full.Compile.Target.Walk.Defs` | `preorderList`: instruction ordinals |
| `Full.Compile.Target.Join.Defs` | `attachHints`, `detachHints` |
| `Full.Compile.Target.Proposals.Defs` | `Proposal`, `Module.proposals` |
| `Full.Compile.Target.Layout.{Defs,Thms}` | Index spaces: `typeList`/`type?`/`funcType?`, `funcTypes`/`tableTypes`/`memoryTypes`/`globalTypes`/`tagTypes`, `importCount`, `numFuncImports`, `spaceSize`, `localTypes`, `indicesInRange`. Proved: defined functions follow the imported ones (`funcTypes_drop`). |
| `Full.Compile.Target.Normalize.{Defs,Thms}` | The **metadata-erased view**, which is opt-in. `Module.eraseMetadata` drops names stored inside types and `hinted` nodes. `Output.eraseMetadata` also drops all metadata and encoding choices. Proved: imports, exports, the function index space, and the type and body counts are kept. |
| `Full.Compile.Binary.Module.Defs` | `outputBytes : Output → Except String ByteArray`, and `moduleBytes` (the payload alone) |
| `Full.Compile.Emit.{Defs,Thms}` | `emit checks o` runs the supplied `TargetCheck`s on the payload, then writes the binary. `emit_ok` proves that a success passed every supplied check and that its bytes are `outputBytes o`. The available checks are `structural` (indices in range, one body per function) and `proposals allowed`. Neither is validation, so `emit []` or `emit [.structural]` guarantees no validity. T5 and T7 plug in as further checks. `erasedBytes` writes the metadata-erased view. |

Evidence (`Binary.ModuleTests`):
- The fixture, written in this shape with three ordinal-keyed hints and two import groups,
  is byte-identical to the reference compiler's binary.
- The bytes of its metadata-erased view contain no custom section and pass
  `wasm-tools validate --features all`. Their printed form equals the reference binary
  after `wasm-tools strip -a`, except that imports are ungrouped.
- Structural comparison is lossless. Dropping one branch hint, or the compilation
  priority, changes the binary.
- Moving hints from metadata onto instructions and back loses nothing.
- `proposals` of the fixture is `[threads, customDescriptors, customPageSizes]`.
- The writer rejects each of the malformed outputs listed above.

## Round-trip relations

Three relations are kept separate:

1. **Structural equality** is equality of `Target.Output`. It is lossless: payload,
   metadata (names, `target_features`, branch and compilation hints) and encoding choices
   all count. It is the default for round trips. Representable hints must survive.
   Decompilation must not drop them, and the writer emits them, checked against the
   reference compiler for all four hint sections.
2. **The metadata-erased view** (`Output.eraseMetadata`, `erasedBytes`) is an explicit,
   opt-in projection.
3. **Parity with upstream's translation** is the table below. Upstream's export, element,
   local, call and cast rewrites are **not** absorbed into either relation. The plan is
   to reproduce modules exactly in our decompiler, using the lowering's policies.
   Where that is impossible, each rewrite gets its own law, guarded by the domain where
   it holds. Examples: a local permutation with its renaming, or `call_indirect` versus
   `table.get` + `call_ref` on a table whose element type matches the call type.

## Round-trip normalization (measured upstream behaviour)

`tests/wax-full/roundtrip/normalize.sh` measures what a Wasm → Wax → Wasm round trip
through the reference compiler changes. It runs on both fixtures, and both recompiled
binaries validate. The script prints the full diff, and the diff after
`wasm-tools strip -a`, which removes all custom sections.

| Change | Class | Fixture |
| --- | --- | --- |
| Names synthesized for unnamed types, parameters, fields, elements, data (`$t_2`, `$x`, `$f`, `$e`, `$d`) | metadata (`name`) | both |
| `target_features` section added for the enabled features | metadata | both |
| Hint payload offsets shift with the code; hint values kept | metadata (`metadata.code.*`) | module |
| Imports regrouped (`env` `g` joins the `env` group; the flattened list is unchanged) | encoding (`Encoding.importGroups`) | module |
| Element segment 0 written with expressions and an explicit table (flag `0x06`) instead of the compact index list (`0x00`) | encoding | module |
| Export order changed (`mem` after `f`) | abstract module, observable in the order of exports | module |
| Declarative element segment dropped; later element indices renumbered | abstract module, needs an index remapping | module |
| Locals reordered (`i32 i32 i64` → `i32 i64 i32`, uses renumbered) | abstract module, local permutation | module |
| `table.get t; call_ref $ft` fused into `call_indirect t (type $ft)` | abstract module. Same results; null trap vs uninitialized-element trap | module |
| `ref.cast_desc_eq (ref null $obj)` refined to `(ref null (exact $obj))` (the descriptor operand is exact) | abstract module, more precise static type | families |

The first three rows are metadata, which the erased view drops. The next two are encoding
choices, which `Encoding` records. The rest change the abstract module and are covered by
no relation here.
A round-trip theorem must allow them, as an index or local permutation or a proved
instruction equivalence, or the decompiler must avoid them. Those choices belong to the
decompilation track.

## Typing (T6): environment, contract and lanes

| Module | Contents |
| --- | --- |
| `Full.Elab.Infer.Defs` | `infer.ml`: the inferred-type lattice (`number`, `int`, `largeInt`, `float`, `null`, `unknown`, …) and union-find cells in a pure `Store` (`make`, `get`, `set`, `merge`), defaults |
| `Full.Elab.Typed.Defs` | The T6→T8 contract. `Annot` holds a node's cells and span; `Typing` holds the store and `TypeInfo` (`make_type_remap`, `struct_field_names`). `Typing.types` is upstream's `typed_module_annotation`, `valType?` is `expr_opt_valtype`. |
| `Full.Elab.Env.Defs` | `typing_env.mli`: `ModuleEnv` (aliases, functions, globals), the per-function `State` (store, scope, labels, returns), `ElabM`, `resolveValType` (`unalias`), `resolveVariable`, `check` (settling a flexible value at an expected type). Also the lane table. |
| `Full.Elab.Literal.Defs` | Literal classification. An integer fits u32 → `number`; fits u64 → `largeInt`. A float is `float` if it is a valid f32, decided by an exact rational comparison with `2¹²⁸ − 2¹⁰³`; otherwise `f64`. |
| `Full.Elab.Numeric.Defs` | Numeric lane: `type_arith` with `check_num_concrete`/`check_int_bin_op`/`check_float_bin_op` |
| `Full.Elab.Body.Defs` | Locals lane and dispatcher: literals, `char`, operators, `get`/`set`/`x op= e`/`tee`, `let` (any number of bindings, annotated or not, with or without initializer), `sequence`, `nop`, function bodies |
| `Full.Compile.Lower.{Namespace,Body}.Defs` | `namespace.ml`, and `to_wasm.ml` for these lanes plus the `Func` field |

**Lanes and the callback API.** The elaborator and the lowering are each a shared
dispatcher plus independent lanes. A lane is written in its own files and wired in with
one line in a registry, so no lane edits the dispatcher.

| Piece | Module | Owner |
| --- | --- | --- |
| Lane API: `Hooks`, `ElabLane`, shared stack, label and join helpers | `Elab.Lane` | integrator |
| Dispatcher: the numeric and locals core, then the lanes in order | `Elab.Body` | integrator |
| Registry: the elaboration lanes in order, `elabFunc` | `Elab.Registry` | integrator |
| Lane API: `LowerHooks`, `LowerLane`, label, block-type and local helpers | `Lower.Lane` | integrator |
| Dispatcher, `lowerFuncWith` | `Lower.Body` | integrator |
| Registry: the lowering lanes in order, `lowerFunc` | `Lower.Registry` | integrator |
| Module driver: environment, fields, attributes, import order | `Lower.Module` | integrator |

To implement a lane:
1. Branch from `wax/full-lower-decls` (#7730).
2. Add `Silmaril/Wasm/Wax/Full/Elab/<Lane>/Defs.lean` defining `lane : ElabLane`, and
   `Silmaril/Wasm/Wax/Full/Compile/Lower/<Lane>/Defs.lean` defining `lane : LowerLane`,
   plus tests that compare with the reference compiler's WAT.
3. A lane must decline (return `none`) every instruction it does not own, before
   changing any state.
4. Sub-instructions go through the hooks, never through another lane.
5. The integrator wires the lane into the two registries, which is one line each.
   Module-level tables a lane needs are already in `ModuleEnv` (types, tags,
   memories, tables, element and data segments).

| Lane | Status | Owner | Upstream |
| --- | --- | --- | --- |
| numeric, including the scalar methods (`Elab.Methods`, `Lower.Methods`) | done | integrator | `type_arith`, `type_cast` (numeric part), `type_*_intrinsic_call` |
| locals | done, except stack holes `_` | integrator (core) | `type_variable_access`, `type_let` |
| holes and block parameters | in progress | integrator: changes the shared stack model | hole handling in `instruction`, `type_block_construct` |
| control | done: `do`, `loop`, `if`, `while`, `br`, `br_if` without values, `return`, `unreachable`, `?:`. Next: `br_table`, `dispatch`, `match` | integrator (`Elab.Control`, `Lower.Control`) | `type_block_construct`, `type_branch` |
| calls: direct, tail, indirect and `call_ref` calls, struct-field calls, `i64::` paths, call hints | #7746 (2859b737). The interim `DirectCall` lane stands in until it is wired. | calls worker | call paths, `type_indirect_call` |
| gc: references, `ref.func`, structs and arrays, array methods, casts and tests, `null`, reference `==`, **`br_on_null`, `br_on_non_null`, `br_on_cast*`, `br_on_cast_desc_eq*`**, subtyping and joins (`RefOps`) | #7749 (d5685e87) | gc worker | `type_aggregate_access`, `type_cast`, `join_value_types` |
| memory: memory and table methods, loads and stores, atomics, SIMD memory accesses, `atomic::fence` | #7748 (1e11e4e7) | memory worker | `type_mem_method_call`, `type_atomic_method_call`, `type_*_mgmt_call` |
| SIMD values: vector-op methods, `v128::…` | #7783 | memory worker | `type_simd_*`, `simd.ml` |
| handlers: exceptions, stack switching, `k::new`/`k::bind` | #7747 (a97b0e07) | handlers worker | `type_exception`, `type_stack_switching` |
| module fields: data and element segments, tables, conditional fields, the declarative segment for `ref.func` | done, including open `#[if]` (see "Unresolved conditionals") | integrator | `module_` |

**Ownership of shared shapes**
- **`br_on_*` belong to the gc lane.** They are reference instructions, and the label
  side goes through the public control primitives `deliver`, `findLabel` and
  `markUnreachable`.
- **Method calls `recv.m(…)`** are claimed by the first lane, in registry order, that
  recognizes the method name and a receiver of the right kind:
  1. numeric methods (scalar receiver);
  2. memory (memory, table or segment receiver), then SIMD values (vector-op names);
  3. gc (array methods on an array receiver);
  4. handlers (continuation methods);
  5. calls, last, which treats any other `recv.m(…)` as a struct-field `call_ref`.

  A lane that must elaborate the receiver to decide restores the state before
  declining. All the numeric, SIMD and memory method names are distinct.
- **Paths `ns::m(…)`** go by namespace: `v128::` to SIMD values, `atomic::` to memory,
  `i64::` to calls, and continuation types (`k::new`, `k::bind`) to handlers.

**Callback and state interface** (`Elab.Lane`, `Lower.Lane`)

Elaboration:
- `Hooks` carries `elabInstr`, `elabSeq` and `refs : RefOps`.
- `RefOps` holds three operations, which the gc lane supplies and the registry puts into
  `Config.refs`:
  - `join : Loc → Cell → Cell → ElabM (Option Cell)`, the reference arms of
    `join_value_types`, returning a fresh bound cell;
  - `sub : Loc → Cell → IValType → ElabM (Option Bool)`, reference subtyping;
  - `eq : Loc → Cell → Cell → ElabM (Option Cell)`, `==`/`!=` on references
    (`ref.eq`). The core calls it before the numeric operator rules.
- `Hooks.elabChecked e i` elaborates in check position (`check_instruction`). It is used
  for a single annotated `let` and for `x = e`. Lanes with a check mode are listed in
  `Config.checked`, for example the gc lane naming an omitted struct type from the
  expected type. Otherwise the instruction is elaborated, then checked.
- A `cast`, and in the lowering a `binOp` whose left operand is a reference, are offered
  to the lanes before the core's numeric rules. This covers the memory lane's fused
  narrow loads and the gc lane's reference casts, `i31.get`, packed reads and `ref.eq`.
- The lowering attaches each instruction's own hints to the last instruction it emitted
  (`attachHintsLast`). Lanes don't attach them.
- Shared helpers:
  - `joinCells h` (returns the joined cell) and `joinExits h` (collects the joined
    cells);
  - `checkWith h`, `checkValues h`;
  - `deliver h`, `findLabel`, `markUnreachable`;
  - `withLabel name targets k`, which returns `k`'s result and the final `LabelInfo`;
  - `seqWith recur body`;
  - `resolveOmitted`, `one`, `annot`.
- `ElabLane.ofRecur name f` adapts a lane written as `elab? recur i`.

Lowering:
- `LowerHooks` carries `lowerInstr` and `lowerSeq`.
- `LowerLane.ofRecur name f` adapts `lower? typing recur i`.
- Shared helpers: `labelIdx`, `inside`, `pushLabel`, `blockTypeOf`, `freshLoopLabel`,
  `labelsIn`, `allocLocal`, `bindName`, `operandType`, `liftE`.

State (`Elab.Env`):
- `State` holds `store`, `locals`, `labels : List LabelInfo` (each with `name`,
  `targets`, `collected` and `taken`), `returns` and `reachable`.
- `ModuleEnv` holds `aliases`, `types`, `functions`, `globals`, `tags`, `memories`,
  `tables`, `elems` and `datas`.
- `Lower.LState` holds `ns`, `locals`, `allocated`, `retLabel` and `labels`.

These are stable. A change is announced on #7730 before it lands.

To claim a lane early, comment on #7730 with the lane name. Pushing a branch named
`wax/full-lane-<lane>` also counts as a claim.

**Evidence.** `Lower.BodyTests` elaborates and lowers five functions. The output matches
the reference compiler's WAT instruction for instruction (unfolded):
- flexible literals settled by an operator and by the result type (`1 << 40` in an `i64`
  function);
- `largeInt`;
- an f32 multiply;
- negative literal folding;
- compound assignment;
- shadowing renamed `$n_2`;
- `!` as `eqz`.

Ten conversions and six control functions also match the reference: inferred `if`
results, `while` lowered to `loop $loop`/`if`/`br`, a labelled block with `br_if` and
`return`, `?:` as untyped `select`, and `loop` with an early `return`. Nine ill-typed or
unsupported bodies are rejected. Literal classification is tested at the
f32 boundary, in decimal and in hex.

### Policies for the decompiler

These policies follow from the lowering. The decompiler targets exact Core + SIMD, up to
necessary normalization.

1. **Locals: order and names.** Parameters are named first. A single-binding `let` reserves
   its name, renamed `x_2`, `x_3`, … on a clash or a keyword (`Namespace`), and declares
   the local at that point. A `let` without initializer declares in binding order. A
   multi-binding `let` stores its values in reverse and allocates in that reverse order.
   To reproduce a module's local declaration order, emit the declarations in that order.
   A leading `let a: t; let b: u;` group does this.
2. **Explicit and implicit types.** An unannotated `let x = e` takes `e`'s type, with
   flexible literals at their defaults: integer `i32`, past u32 `i64`, float `f64`,
   `null` `&?none`. A value read from an alias-declared variable carries the alias.
   Annotate a binding whenever the local's type differs from that. Examples: an `i64`
   initialized from a small literal, a reference supertype, an alias.
3. **Typed `select`** (`to_wasm.ml` L1353–58 and L2061–70). `c ? a : b` lowers to untyped
   `select` (`0x1B`) for a numeric or vector result, and to `select (result t)` for a
   reference result. A typed `select` at a numeric or vector type arises only from an
   alias ascription `(c ? a : b : t)` with `type t = i32;`. Reproducing it exactly needs
   that ascription. Without it, the round trip normalizes `0x1C … i32` to `0x1B` (same
   semantics, different bytes).
4. **Holes and sequences: no fusion.** The lowering is compositional:
   - `_` emits nothing (its value is already on the stack);
   - a sequence is the concatenation of its parts;
   - every construct has one fixed instruction pattern.

   The lowering never fuses instructions. Any rewrite in a round trip is therefore the
   decompiler's choice. The reference decompiler's `table.get` + `call_ref` →
   `call_indirect` and its dropped declarative segment are examples
   ("Round-trip normalization"). An exact decompiler should emit holes and sequences
   instead.
5. **`char`.** `'a'` lowers to `i32.const 97`. Upstream keeps a WAT-only `(@char "a")`
   node, which the shared text spelling does not have (T3/T4 may add it). The binary is
   the same.

## Text-instance foundation (for T3/T4)

The text spelling is published separately, so that the text resolver (T3) and the WAT
printer (T4) can build on it without duplicating it:

- `Full.Compile.Target.Text.Defs` defines `Spelling.text`, the counterpart of `Ast.Text`.
  Indices are `TIdx`, either a number or a symbolic `$id`. Labels are `Option String`.
  Type uses are `Option TIdx × Option TFuncType`. Aliases are the alias's name. Constants
  are literal text (`TConst`, `TV128`). `TInstr` is the text instance's instruction type.
- `Full.Compile.Target.TextModule.Defs` defines the text module, the counterpart of
  `Ast.Text.modulefield` and `module_`. It has inline exports, typed numeric data runs,
  string globals, `(@feature)`, `(@type)` aliases and `(@if)` fields. Hints stay on the
  instructions as `hinted` nodes, which correspond to the WAT `(@metadata.code.…)`
  annotations.

Each track uses the text module in one direction:

| Track | Use |
| --- | --- |
| T8 lowering | produces it |
| T3 resolver | consumes it and produces `Target.Output` (`Target.Module.Defs` in the T2 shape) |
| T4 printer | prints it |

Conventions of the text contract, as T3 (#7744) relies on them:
- **Absent type use.** A function or tag with no type use may be `(none, none)`, which
  reads as the empty signature. Upstream's parser produces `(None, Some empty)`; both
  denote the same type.
- **Immediate order.** `memoryInit` and `tableInit` carry their immediates in text order
  (memory or table first, then the segment) in both instances. The binary encoder
  writes the wire order.
- **Hints and priorities.** Hints stay on instructions as `hinted` nodes, and
  compilation priorities stay on `.func`. The resolver moves both to the
  ordinal-keyed `Metadata`.

## The full pipeline and its conformance profile

`Silmaril.Wasm.Wax.Full.Pipeline` composes the stages into one entry point, and the
`wax-full-lean` executable (`tools/wax-full/WaxFullLean.lean`) exposes it with the
reference command line:

```
frontEnd (#7751, #7763) → Lower.lowerModule (#7730) → Resolve.module_ (#7744) → Validate.checkModule (T5) → Binary.outputBytes
                                                     ↘ Wat.renderModule .plain (#7744)
```

- `Pipeline.compile` and `compileWat` take Wax source bytes.
- `compileDecomp` takes a decompiler's `Module DecompInfo`. It erases the width
  expectations (`Module.mapInfo DecompInfo.erase`, contract v2) before lowering.
- Errors are structured:
  - `parse`, `specialize` and `typing` are rejections;
  - `unsupported (owner)` is a construct a lane or module field does not implement yet;
  - `invalid` is the target validator's rejection of an emitted payload, a lowering
    bug; the validator runs before any bytes are written, and a payload it does not
    cover is `unsupported (T5)`;
  - `resolve` and `encode` are failures of the later stages.
- The driver prints `unsupported (OWNER): …` or `error: …`. Only the former matches
  the candidate's `--unsupported '^unsupported'`.

## C2 evidence: the full compiler against the reference

This section is the durable record of the full compiler's conformance evidence. It is
evidence for C2, not its closure: it records what the run on one commit shows and what
it leaves open (Gaps, below). It owns the candidate's results. The corpus, the harness and the reference records belong to
the conformance lane (`docs/projects/wasm-wax-conformance.md`), which this section does
not restate.

### What was run

- **Candidate:** `main` at `104d577bbf` (2026-12-05), which includes the pipeline
  (#7861), the lanes and every fix up to #8031, #7992 and #8042.
- **Toolchain:** `leanprover/lean4:nightly-2026-11-05` (`lean-toolchain`).
- **Reference:** `wax` v0.3.0, the release binary `wax-linux-x86_64` of `ocsigen/wax`
  (commit `a7cd5b17`). Its SHA-256 is
  `b30db250acb3f50f38e46177120fe43de22a296fd263f8cef61681987dd7c9ed`, pinned in
  `tests/wax-full/harness.py` and installed by `python3 -I tests/wax-full/harness.py fetch`.
- **Validator and WAT reader:** `wasm-tools` 1.262.0 (`e22db44da`), SHA-256
  `fe6a056dc03269b06f53e0cff926101c17d4f4ea37fbaa077d049c0d18acb211`, installed by
  `tools/wasm-tools/tests/fetch-pins.sh wasm-tools`.
- **Corpus:** the 410 cases on `main` (18 families: 196 expect accept, 212 expect reject,
  2 recorded reference crashes). A supplementary run used `main` plus the 6 cases of the
  open corpus PR #7999.

```sh
lake build --wfail wax-full-lean
python3 -I tests/wax-full/harness.py candidate --compiler .lake/build/bin/wax-full-lean --wat \
  --wat-arg=--desugar --unsupported '^unsupported' --xfail tests/wax-full/xfail/wax-full-lean.txt
# metadata compared byte for byte instead of by presence:
python3 -I tests/wax-full/harness.py candidate --compiler .lake/build/bin/wax-full-lean \
  --strict-metadata --unsupported '^unsupported' --xfail tests/wax-full/xfail/wax-full-lean.txt
```

### Results

| run | result |
| --- | --- |
| `main`, 410 cases, `--wat` | `pass=1174 xfail=21 fail=0 xpass=0 unchecked=3 unsupported-cases=0` |
| `main`, `--strict-metadata` | 196 of 196 metadata checks pass (all hint sections byte-identical, 9 cases carry them), 0 fail |
| `main` + #7999, 416 cases, `--wat` | `pass=1192 xfail=21 fail=0 xpass=0 unchecked=3 unsupported-cases=0` |

The `--strict-metadata` run omits `--wat`, so it reports the 21 `wat` entries of the
expected-failure file as stale and exits 1. Its `fail` count is 0.

Every case is tested, and none is unsupported. The harness counts 389 cases as agreeing
on all their checks. That count includes `memory-data/crash_drop_block_segment`, whose
comparisons are unchecked (below), so **388 cases are fully compared and agree**. 21 have
an expected `wat` failure, and 1 has unchecked comparisons.

Each check, from the profile (`--profile-out`):

| check | what it compares | pass | expected failure | unchecked |
| --- | --- | --- | --- | --- |
| `accept` | the verdict (reject cases are judged on this alone) | 410 | 0 | 0 |
| `core` | SHA-256 of the binary's non-custom sections against the reference's | 196 | 0 | 1 |
| `metadata` | hint custom sections present (and, with `--strict-metadata`, byte-identical) | 196 | 0 | 1 |
| `validate` | `wasm-tools validate` on the candidate's binary | 197 | 0 | 0 |
| `wat` | the candidate's `-f wat`, parsed by `wasm-tools parse`, reassembles to the candidate's own core sections | 175 | 21 | 1 |

### Binary and IR validation versus WAT reassembly

These are separate claims and are reported separately.

- **Bytes and IR.** The pipeline runs the target validator (`Validate.checkModule`, T5)
  on the resolved IR before writing any bytes. In this run it rejected no payload and
  found none outside its scope. Independently, every binary the candidate wrote for an
  accept-path case was checked with `wasm-tools validate --features all`: 197 of 197
  are valid. The `core` check then compares the **core sections** of those binaries,
  every non-custom section, with the reference's: 196 are byte-identical, and one is the
  reference crash. The **full binaries** are not claimed identical. Custom sections are
  compared only as the `metadata` check describes: hint sections by presence, or byte
  for byte with `--strict-metadata`. The `name` section is not compared.
- **WAT.** The candidate's `-f wat --desugar` output (plain WAT) was read back with
  `wasm-tools parse`, and the result was validated with `--features all`. 190 of 197
  parse and validate. 175 also reassemble to exactly the candidate's binary (the `wat`
  check), and one more, the reference-crash case, is valid but has no `wat` comparison.
  14 are valid but reassemble to other sections, and 7 do not parse. All 21 are cases
  where the reference's own WAT fails the same way (below). WAT agreement is a
  statement about text that `wasm-tools` reads back. It says nothing beyond the binary
  check about semantics.

Independent validation by feature family (accept-path cases; `--features all`):

| family | binaries valid | WAT parses and validates |
| --- | --- | --- |
| conditional | 15/15 | 15/15 |
| control | 12/12 | 12/12 |
| custom-descriptors | 7/7 | 7/7 |
| exceptions | 11/11 | 11/11 |
| functions | 11/11 | 11/11 |
| gc | 13/13 | 13/13 |
| hints-metadata | 10/10 | 10/10 |
| lexical | 10/10 | 8/10 |
| literals | 15/15 | 11/15 |
| locals-globals | 10/10 | 10/10 |
| memory-data | 13/13 | 12/13 |
| operators | 13/13 | 13/13 |
| simd | 11/11 | 11/11 |
| stack-switching | 9/9 | 9/9 |
| strings | 12/12 | 12/12 |
| tables-elem | 12/12 | 12/12 |
| threads-wide | 7/7 | 7/7 |
| utf8 | 6/6 | 6/6 |
| **total** | **197/197** | **190/197** |

### Every expected failure and unchecked result

All 21 expected failures (`tests/wax-full/xfail/wax-full-lean.txt`) are `wat` checks.
Each case's `family.toml` declares a WAT limit: the reference's own WAT fails the same
reassembly check. In every one the candidate's binary agrees with the reference's
(`core`). None is a candidate defect. The candidate's WAT was compared with
`wax -f wat --unfold`, with the case's arguments, ignoring comment and blank lines.

| case | how the WAT fails | cause | candidate WAT vs reference |
| --- | --- | --- | --- |
| `exceptions/tag_decls`, `tag_result`, `try_void_propagate`, `structured_try`, `try_fallthrough`, `throw_ref`, `try_table_branch`, `try_legacy` | reassembles to other sections | implicit type numbering: the reference numbers function types before tag types, `wasm-tools` in text order | identical |
| `stack-switching/resume_throw`, `switch` | reassembles to other sections | the same numbering | identical |
| `memory-data/declarations`, `simd/data_v128` | reassembles to other sections | the reference emits a DataCount section, `wasm-tools` only when code needs it | identical |
| `functions/compact_imports_shared` | reassembles to other sections | the binary uses the shared-type compact import group (`0x7E`); its WAT reads back as per-item groups (`0x7F`) | identical |
| `tables-elem/call_indirect` | reassembles to other sections | element segment flag 4 (reference) vs 6 (`wasm-tools`) | same tokens; the reference wraps long lines |
| `literals/float-f64-overflow`, `int-huge-to-f64-overflow`, `nan-zero-payload`, `nan-payload-overflow` | does not parse | an out-of-range float constant printed unchanged | identical |
| `memory-data/numeric_run_leading` | does not parse | `(data $w (i32 1 2 3))` read as an active offset | identical |
| `lexical/comment-only` | does not parse | an empty module | the candidate prints nothing; the reference prints only comments |
| `lexical/module-name-empty` | does not parse | the identifier `$""` | same tokens; the reference keeps a comment and breaks a line |

The 3 unchecked results are the `core`, `metadata` and `wat` checks of
`memory-data/crash_drop_block_segment`. The reference fails an assertion on it
(`to_wasm.ml` line 223, exit 125), so there is no reference output. Its intended outcome
is accept. The candidate accepts it, and its binary passes `wasm-tools validate`. The
other recorded crash, `locals-globals/crash_let_untyped`, has intended outcome reject.
The candidate rejects it, and that is its only check.

### Public entry points and their tests

| entry point | input | tested by |
| --- | --- | --- |
| `Pipeline.compile` | Wax source bytes → binary | the whole corpus run (through `wax-full-lean`), and `Pipeline.Tests` (one module whose **full binary**, name section included, equals `wax` v0.3.0's byte for byte; rejections; conditionals, validation, repeated parameter names on all six declaration paths) |
| `Pipeline.compileWat` | source bytes → WAT | the corpus `wat` check (plain mode, `--desugar`). `Pipeline.Tests` checks both outcomes for an unresolved conditional: the **rejections** (plain mode, and binary through `compile`) by message, and the **successful** Wax WAT `(@if …)` output against the reference's text. At the evidence commit `104d577b` only a rejection was tested, and Wax WAT reported the conditional as unsupported; the successful output came with #8057 (see "Unresolved conditionals"). |
| `frontEndString` / `frontEnd` | a string or bytes → `Module Loc` | `Pipeline.Tests` (validation guard, annotation-erasure guard) |
| `Pipeline.compileDecomp` | a decompiler's `Module DecompInfo` → binary | `Pipeline.Tests`: a **synthetic annotation-erasure regression**. A parsed module is given a width claim on every node (`.contextual`) and compiles to the same bytes as its source. It is not a decompiler round trip: no decompiler output is involved. |
| `Lower.lowerModule` | the AST → the text module | `Lower.ModuleTests`, `BodyTests` and the lane tests |

### Gaps

These are the known real gaps, not expected failures counted as passes:
1. **Unresolved conditionals.** At the evidence commit, `#[if]` left open by `-D` was not
   lowered to WAT, and no corpus case asks for it. This is separate implementation work,
   recorded in its own section ("Unresolved conditionals"). #8057 lands the module-level
   part after this run, and the statement-level part follows #8064; the forms listed
   there as unsupported remain open.
2. **Error messages are compared as verdicts only.** Matching messages and locations are
   tested for a few rules, such as repeated parameter names, but not in general.
   Repeated type and alias names (`Lower.Check.checkTypeNames`) follow upstream's
   registration order among name and signature checks. One known precedence limit
   remains: an invalid definition in an earlier type (an unbound type reference, say),
   which upstream reports first, is reported after a later repeated name here, because type
   references are resolved later in this pipeline. The verdict is the same.
3. **Corpus scope.** Agreement is on these cases and these checks. Constructs no case
   exercises are untested, and a family that agrees does not mean every module of that
   family agrees. #7999 adds 6 cases, all of which agree.
4. **WAT readable only as the reference's is.** In 7 cases the candidate prints WAT that
   `wasm-tools` cannot parse, exactly as the reference does. This is parity with the
   reference, not with the WAT specification.
5. **Not a proof.** The relation between the pipeline and upstream is tested, not proved.
   Its stages carry their own theorems: emission checks (`Emit`), the resolver's
   type-use lemmas, and the decoder and validator theorems of T5.

Earlier runs exposed disagreements that are now fixed:
- Packed numeric data runs use [WAX's signed Int32 range check](https://github.com/ocsigen/wax/blob/a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047/src/lib-wasm/misc.ml#L25-L38).
  For `data a = [i8: 0xffffffff];`, `0352f5e879` printed the reference WAT but
  rejected the binary. `Resolve.packedDataBits` now reads the sign-extended hex
  spelling as `-1` and emits `ff`. `Pipeline.Tests.packedHex` checks both text
  modes and the entire binary for i8/i16 scalars and vector data lanes. Instruction
  lanes keep their own width check. `Resolve.packedDataBits_signExtended` proves
  the lane value given the 32-bit read and range, not end-to-end compilation or
  WAT reassembly. The `numeric_run_leading` WAT limit above is independent.
- WAX [checks a `match` as a branch ladder and recovers the typed scrutinee](https://github.com/ocsigen/wax/blob/a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047/src/lib-wax/typing.ml#L10797-L10840).
  Its [second lowering](https://github.com/ocsigen/wax/blob/a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047/src/lib-conversion/to_wasm.ml#L1969-L2004)
  uses that scrutinee as the source of each generated cast. In the
  [null-first case](../../../tests/wax-full/cases/gc/match_null_first.wax) the source is
  `anyref` even though the first test's fall-through is non-null. This changes the
  source-nullability bit in Wasm as well as the WAT. `Elab.Control.matchCastSources`
  carries the recovered cell on a singleton sequence around each later cast's
  operand. The nested test keeps its refined result. A polymorphic first cast
  [retains the source cell](https://github.com/ocsigen/wax/blob/a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047/src/lib-wax/typing.ml#L5666-L5688)
  so lowering can use [each target in turn](https://github.com/ocsigen/wax/blob/a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047/src/lib-conversion/to_wasm.ml#L236-L286).
  Explicit branches keep their own sources. `Elab.GC.checkMatchCasts` applies WAX's
  [cast compatibility rule](https://github.com/ocsigen/wax/blob/a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047/src/lib-wasm/validation.ml#L2875-L2880)
  during elaboration so both WAT modes also reject [an incompatible target](../../../tests/wax-full/cases/gc/reject_match_nullable_target.wax).
- For [`StructDesc`](https://github.com/ocsigen/wax/blob/a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047/src/lib-wax/typing.ml#L9392-L9508),
  the descriptor determines the field types even when the result type is annotated.
  [`struct.new_desc`](https://github.com/ocsigen/wax/blob/a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047/src/lib-conversion/to_wasm.ml#L1672-L1682)
  takes the fields in declaration order and the descriptor last.
  `Elab.GC.construct?` uses `Calls.trailingOperand` so the descriptor can read a
  local initialized by a field and its own writes cannot initialize earlier reads.
  The `..` form (`StructDefaultDesc`) has no field operands and still checks that
  every field has a default. See [the reordered fields](../../../tests/wax-full/cases/custom-descriptors/descriptor-init.wax)
  and [the rejected read](../../../tests/wax-full/cases/custom-descriptors/descriptor-init-too-late.wax).
- In [the `T::bind` constructor](https://github.com/ocsigen/wax/blob/a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047/src/lib-wax/typing.ml#L6384-L6426),
  the last operand supplies the source continuation type. Its leading parameters give
  bound blocks their omitted result types. `Elab.Handlers.elabContConstruct` uses
  `Calls.trailingOperand` to check local initialization in Wasm stack order.
  For an initially unassigned non-null `k` and compatible types, `T::bind(k := g, k)`
  succeeds and `T::bind(k, k := g)` fails during typing. The
  [dedicated `contBind` node](https://github.com/ocsigen/wax/blob/a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047/src/lib-wax/typing.ml#L5902-L5916)
  already carries both type names and checks operands in order as written. See
  [`Handlers.Tests`](../../../Silmaril/Wasm/Wax/Full/Compile/Lower/Handlers/Tests.lean)
  and the [nested bind case](../../../tests/wax-full/cases/stack-switching/bind_init.wax).
- The receiver of `resume`, `resume_throw`, `resume_throw_ref` or `switch` supplies
  the continuation type for checking the arguments. As in
  [upstream's method typing](https://github.com/ocsigen/wax/blob/a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047/src/lib-wax/typing.ml#L6318-L6359),
  its local reads and writes follow the value arguments. `Elab.Handlers.elabContMethod`
  uses `Calls.trailingOperand`, which already handles `call_ref` callees and
  `call_indirect` indices. See `Pipeline.Tests` and the
  [stack-switching cases](../../../tests/wax-full/cases/stack-switching/family.toml).
- Statement-level `dispatch` and `match` share the enclosing stack and local scope.
  As in [upstream's statement typing](https://github.com/ocsigen/wax/blob/a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047/src/lib-wax/typing.ml#L10768-L10812),
  `Elab.Control.inlineBody` runs the lowered sequence with `seqWith` in the current scope.
  The last written dispatch arm (regardless of the table's default target) and the match
  default follow the generated blocks. Their `let` bindings, shadowing and initialization
  persist until the enclosing scope ends. Earlier arms and explicit nested blocks retain
  their own scopes. Operands are still elaborated in isolation. See `Pipeline.Tests` and
  the [control cases](../../../tests/wax-full/cases/control/family.toml).
- Each comma-separated tuple item must produce exactly one value
  ([#10086](https://github.com/hiloopai/silmaril-lean/pull/10086)). For example,
  `return (dispatch 0 [ else 'a ] { 'a: {} }, 1);` fails during typing because the
  first item produces no value. Parentheses alone preserve an expression's result count.
  [`TupleOperandTests`](../../../Silmaril/Wasm/Wax/Full/Pipeline/TupleOperandTests.lean)
  covers void and multi-result items, including the shadowing cases that produced invalid WAT.
- `Lower.Check`;
- the custom-descriptors gate;
- the type-section check after splice expansion;
- the reference's hash order for `elem declare`;
- uninitialized non-null locals;
- `br_if` with values;
- divergent final blocks;
- trailing values in check position;
- exact references to defined functions;
- recursion groups;
- repeated parameter names;
- synthesized function types (`Lower.Reuse`, upstream's `make_type_remap`). A function
  used as a value has the synthesized type `<func:f>`. Upstream rewrites each reference
  to it to a declared type of the same shape in scope; the Lean lowering kept
  `<func:f>`. Otherwise upstream emits the synthesized type as an extra definition,
  which the Lean lowering did only when an instruction referred to it. So a global or
  local whose type was `(ref $<func:f>)` referred to a type it never defined: invalid
  WAT in `-f wat` and `--desugar`, and "unknown type" in `-f wasm`. Examples:
  - `const f = id;` with `fn id(x: i32)`;
  - upstream's `type-alias.t/reuse.wax` and `unused-types-lowered-names.t/inferred.wax`,
    which upstream accepts in every mode.

  The key (`reuse_key`) is the definition as written, plain aliases expanded and
  conditional ones kept by name. Upstream's key keeps each parameter's annotation, so
  only a final, parameterless function type without a supertype or descriptor is ever
  reused.
  - **Scope:** the top-level types, the last of a shape winning; inside a conditional
    branch, its own types first, the first of a shape winning, then the enclosing scope.
  - **`rec` groups:** upstream also reuses a member of a `rec` group of several types, and
    then rejects the module ("Type mismatch: this produces a value of type '(ref (func
    …))', but type '(ref $b)' is expected"), since that type is not the function's own.
    Here such a reference is reported **unsupported** in every mode, never accepted, and
    not with upstream's message (`Reuse.recSentinel`).
  - **Same-name functions in disjoint branches** (several inline signatures for one
    name): `<func:f>` resolves with the function the scope sees. With owner scopes that
    is the function the scope's run selects (`Reuse.visibleSigs`: its selection
    flattened, one function per name, shared with that run's environment), as each
    owner run types `<func:f>` upstream. Without owner scopes (a string or version
    condition) the heuristic lowering is unchanged: the name is not reused, and such
    modules stay unsupported as before (`Pipeline.Tests`).
    - Upstream's `reuse_same_name` (`get` returning `i32` or `i64`, each branch's global
      reusing its own declared type): unsupported before this, because both globals
      kept `$<func:get>`, whose one definition took the first signature, so the
      combined output was invalid under `not p`. Now it has upstream's tokens, and its
      stitched outputs agree in both configurations.
    - Use from a nested branch that declares no `get`: before, accepted with a fresh
      `$<func:get>` where upstream reuses `$ti`, a silent difference. Now it is
      upstream's.
    - An imported `get` in one branch and a defined one in the other: upstream's tokens.
    - Still a gap: a use outside both branches, and two signatures with no declared type
      to reuse (one extra `<func:get>` type). Upstream rejects its own stitched output
      in both; here they are unsupported (`EXPECT_GAP`).
    - One branch's `get` declared with a named type (`fn get: ti`), the other inline
      (`reuse_same_name_named`). Each function name's reference type, in elaboration,
      used to be one per module (`funcRefsOf` over the flattened module: the first
      declaration's, `ti`), so the else branch's global was typed `ti` and the combined
      output invalid. With owner scopes it is now the declaration the scope's run sees
      (`FieldCtx.cfgOf`), with the same flattened selection as the run's environment and
      visible signatures. This covers the top level (primary run), each side (its owner
      run), and each replayed run of a body. A named type keeps its identity (`$ti` by
      name); an inline signature is `<func:get>`, then reused by `Reuse`. Upstream's
      tokens hold in either arm order, imported or defined, named in both arms, from a
      nested branch, and through replay (`stitch.py`, `reuse_named_*`). Without owner
      scopes the module's table is unchanged (`Pipeline.Tests`).
    - A statement-level conditional calling a per-arm global in each run
      (`reuse_named_replay_global`). The body's statement sides were elaborated per run
      but lowered once with the scope's synthesized-type remap, so the else run's
      `call_ref $<func:get>` was neither remapped to `$tl` nor emitted (unsupported).
      Each side of a statement-level conditional is now lowered with the remap of the run
      owning it (`TypeInfo.sideRemap`, set from the replay's per-run selections, with
      owner scopes only). Upstream's tokens hold in either arm order, with inline
      signatures in both arms, and with nested statement conditionals
      (`reuse_replay_global_*`).
    - Such a side whose synthesized type has no declared type to reuse
      (`reuse_replay_global_noreuse`): accepted with upstream's tokens since generated
      declarations are checked as a set (below). It was unsupported, because owner-run
      parity compared the top-level `(type $<func:get> …)` with run 0's reference by
      position.
  - **Generated type declarations in the owner-run parity**
    (`Provenance.checkGenerated`, called by `ownerParity`; no lowering change). A
    generated declaration is a single-member top-level type field whose name starts with
    `<` (`<func:f>`, `<string>`), which Wax source cannot spell, emitted after every other
    field. Upstream records one per reference anywhere in the stitched module and emits
    them once, unguarded, in its hash table's order, so they belong to the module, not to
    a run. They are split off the combined output and off each run's reference
    (`splitGenerated`), and checked as a set:
    - one declaration per name;
    - no conflict: a name has one definition across the combined output and every
      reference (otherwise the module is refused);
    - exact bidirectional union: the combined declarations are the union of the
      references' (each included; none from no run);
    - order: the hash table's traversal order over the union (`HashOrder.foldOrder`),
      derived from the union, not from the output.

    The other fields keep the piece-by-piece parity, and per-run validation, ownerless
    lowering and every other gate are unchanged. Without generated declarations,
    `ownerParity` returns the piece-by-piece result before computing any of this, after
    only the split (a linear scan of the combined output and each reference for trailing
    generated fields) (a
    replay-heavy module: 7.39 s on main, 7.34 s here). The check fails closed (not checked,
    so the isolated guard decides, as before) where equal definitions might not mean the
    same type in every configuration, or where the set does not fix the order:
    - a generated declaration that is not trailing, or fields and provenance of
      different lengths;
    - a numeric type index in any type definition or field value type, in the combined
      output or a reference. Production lowering writes every type index by name
      (`Lower.Types.index`, `Memory.index`); it numbers only branch labels (`labelOf`,
      `labelIdx`). A numeric index could denote a generated slot, whose index differs
      between a reference and the union. `Pipeline.Tests` retypes a real input's global
      `(ref 1)` and checks this exact refusal.
    - a definition referring to a name that is not stable. A stable name is declared
      at the top level outside every conditional, exactly once (types and aliases share
      one namespace), never also inside a conditional, and refers only to stable names,
      by name (`stableNames`, a linear worklist over reverse references). The front end
      accepts a top-level type or alias repeated at the top level or redeclared in a
      branch, where upstream reports "A type named 't' is already bound": a pre-existing
      wrong accept, separate from this check, which excludes such names;
    - a stable name declared differently, or not exactly once, at the top level of some
      run's reference (`stableAcrossRuns`, comparing the whole recursion group or alias
      type): the lowering invariant behind using the combined output's names for every
      run. `Pipeline.Provenance.Thms` proves the indexed check equal to this list
      specification (`stableAcrossRuns_iff`, `stableAcrossRuns_decl`). That statement is
      about lists of top-level declarations only, not environments, order or compiled
      modules;
    - two union names in one final hash bucket. Their order would need upstream's
      reference event order, which the set does not carry, so modules with many
      generated types (such that two collide) fail closed. With 2n = 100 to 400 of them,
      the guard decides, as on main, with no measurable cost (0.67 s against 0.68 s at
      n = 200).

    Evidence:
    - the no-reuse replay, nested branches with five generated types (`ord2`,
      `gen_order_nested`) and a definition referring to a top-level alias (`gen_alias`)
      pass with upstream's tokens;
    - a definition referring to a type declared per arm (`gen_conditional_ref`) fails
      closed, and the isolated guard accepts it, as on main;
    - one name with two definitions (`gen_conflict`) is refused by per-run validation
      first (`EXPECT_GAP`, upstream rejects it).

    Upstream's own non-commutation (its stitched output carries every generated type in
    every configuration) is pinned separately in `REFERENCE_NONCOMMUTING`, not counted as
    parity success. The conflict, union, order and fail-closed rules are pinned on
    constructed declarations in `Pipeline.Provenance.Tests`.
  - **Emission:** when an instruction refers to it, or a value type of a function,
    global, table or element segment does, at any depth of `(@if …)`. Imports, tags and
    type definitions are not visited, since a synthesized name cannot be written there.
    The order is the reference's hash-table traversal (`HashOrder`), checked
    byte-for-byte on modules with six names reached first by values or by instructions
    in different orders.
  - **Pinned:** the corpus `functions` family (`synth_reuse_alias`, `synth_reuse_plain`,
    `synth_extra_param`, `synth_extra_global`), and `stitch.py` (upstream's `reuse-func`
    and three branch-scope fixtures, with the branch's first-wins pinned as upstream's
    own non-commutation).

## Unresolved conditionals

Upstream (`wax` v0.3.0) treats a `#[if]` that `-D` leaves open in three ways. It types
every configuration, reporting an error with the configuration it is reachable in
("Hint: reachable when debug"). With `-f wat` it prints the survivors as Wax WAT
`(@if $c (@then …) (@else …))`. With `-f wat --desugar` it refuses them ("A conditional
annotation cannot be desugared to plain WebAssembly text."), and in binary it refuses
them too (`Conditional_in_binary`).

The full compiler does the same for module-level and statement-level conditionals:
- **Typing.** `Pipeline.checkConfigurations` enumerates the configurations
  (`Conditions`, below), applies each by rewriting every open condition to its value and
  specializing (`Preprocess.specialize`), and runs the whole lowering on it. Identical
  specializations run once, and the first failure is the verdict. An ill-formed
  condition is upstream's error.
- **Configuration forms: struct field accesses.** Once every configuration has
  type-checked, `checkConfigurations` rejects a struct field access whose form differs
  between configurations (`configurationFormError`). This is upstream's
  `report_configuration_forms` for its `Field_form`: a module lowered as one gives each
  access a single `struct.get`/`struct.set`, which reads or writes another field in a
  configuration where the field is elsewhere. The implemented subset:
  - **Collected.** Each configuration's lowering records, with `collectForms`, every
    `structGet`/`structSet` in its function bodies (`Lower.fieldForms`, over every
    operand and body). A form is the access's source span, the receiver's declared struct
    type (`ref $t` or exact), and the field's numeric position in that type: its first
    field of that name, `..` splices expanded.
  - **Not collected.** A receiver that is not such a type records nothing (an abstract
    heap type, an array, a method dispatch on a value without that field), as upstream.
    Global and other initializers are not walked: a struct access is not a constant
    expression.
  - **The rule.** Forms are keyed by span across configurations; an access is rejected
    when two of its forms name different types with the field at different positions.
    The same position in different types is accepted, and so is the same type name at
    different positions (a type redefined per configuration). An access inside a
    conditional branch is compared across the configurations that select it. Each
    distinct specialization contributes its forms once; they are sorted by span once
    and grouped, and each group is decided in linear time (`formsConflict`, at most
    three scans; checked against the pairwise rule on every small group in
    `Pipeline.Tests`).
  - **Diagnostic and precedence.** The first rejected access in source order is reported,
    with upstream's text and the access's span ("The field `f` is at a different
    position in the struct types this value has under different conditional
    annotations, so this access has no single WebAssembly form."). It is a typing error,
    so in `--desugar` and binary it comes before the refusal to emit open conditionals,
    as upstream's does. A configuration's own type error comes first.
  - **Conditional-alias literals and casts** (`Literal_form`, `Cast_form`). A value
    alias defined under a conditional annotation, at any depth
    (`conditionalAliasNames`, from the module before specialization), may stand for
    different types per configuration. Each configuration's lowering records
    (`Lower.aliasForms`), in every function body and global initializer:
    - an integer, float or `null` literal whose inferred type carries such an alias,
      keyed by its span (a negated integer or float literal keyed by the literal and
      reported whole, `-1`);
    - a cast to such an alias, keyed by its span, unless its operand's type already
      carries that alias (the identity in every configuration, which upstream makes an
      ascription).

    Each records the value type it lowers to there. **Collection boundary:** function
    bodies and global initializers (`const`/`let` globals, in the second lowering pass
    only, since the first types them too). Table, element and data initializers are not
    walked, for these forms or for field accesses. Upstream's walk
    (`iter_module_instr`) covers every instruction, so a conditional-alias literal there
    is a remaining gap; no fixture is known to reach one. A key that collects two different
    types is rejected, with upstream's text at the earliest span recorded: "This literal
    takes the type of the type alias `n` and has no single WebAssembly form: the alias
    stands for different types under a conditional annotation.", or "This cast to the
    type alias `n` has no single WebAssembly form: …". Errors of the three kinds are
    reported in source order, the earliest first, as upstream sorts its report.

  `stitch.py` pins upstream's `cond-field-position.t` fixtures, verbatim:
  - `field_position_moved` (`FORM_REJECTED`): rejected without `-D` in all three modes,
    with the candidate's exact line at `make().f` (bytes 243-251, upstream's 17:12);
    `-D p` and `-D p=false` both accept, with the reference's output.
  - `field_position_same` (in `FIXTURES`): both accept, with the reference's tokens.
  - From upstream's `type-alias.t`, verbatim: `alias_cast`, `alias_negative`,
    `alias_null`, `alias_literal` and `alias_literal_nested` (`FORM_REJECTED`: all three
    modes, exact spans equal to upstream's line and column, every `-D` assignment
    accepted); `alias_literal_same` and `alias_cast_branches` (in `FIXTURES`).

  `Pipeline.Tests` pins the rule on forms, and these sources with `wax` v0.3.0's
  verdicts: an access in a statement-level branch and one under another variable
  (rejected), a `struct.set` (rejected), an annotated receiver and a type redefined per
  configuration (accepted), and a configuration's type error taking precedence.

  Before this check, owner-run parity accepted `moved` with `struct.get $s1 $f`, which
  reads `a` when `make` returns an `s2`. Upstream stitches the same, and it is the form
  check that rejects it.
- **Lowering.** `Lower.lowerModule` lowers a `#[if]` field to `Text.ModuleField.moduleIf`
  with each branch lowered in turn (`Lower.lowerFields`). The module-wide environment is
  the union of the branches' declarations, with each branch lowered in its own scope
  (`branchScope`: its types, aliases, functions, tags, memories, tables and element
  segments first). The code after a conditional sees the then-branch's first.
  This is a **heuristic**, not upstream's algorithm. Upstream (`Cond_plan`) lowers the
  module in runs: a primary run preferring then-branches whose guards are satisfiable,
  then owner runs, each branch's code taken from the run that owns it, then stitches the
  results. Our scope starts from the flattened union and prefers immediate declarations,
  which can type code differently from the owner run. Examples: correlated sibling
  guards, an inner branch whose declaration was selected by an earlier condition, or a
  primary run that skips an inconsistent then-branch.
  The stitched output is then validated in every configuration
  (`Pipeline.checkStitchedCommuting`: its `(@if …)` resolved, then `Resolve.module_` and
  `Validate.checkModule`), as upstream validates its stitched output. Neither outcome
  is a verdict on its own:
  - **Rejections come only from configurations typed on their own**
    (`checkConfigurations`: each specialized module lowered alone, as `-D` would). A
    failure of the combined output after they all type-check is **unsupported** ("the
    combined output is invalid in a configuration … not decided"), in every mode: in
    plain WAT and binary it is reported instead of the refusal, because upstream may
    report a type error there first (`reportedBeforeRefusal`). This leaves a
    differential gap where upstream's own stitched output is invalid. Examples: a
    function or an alias with different types per branch used outside them
    (`cond/owner/fn_sig.wax`, `glob.wax`), which upstream rejects.
  - **The reasons name what is missing.** With the owner plan, an invalid combined
    output is reported as "with upstream's owner plan; only configurations typed on their
    own reject, so this is not decided". A failure of the combined output is never
    decisive, with or without the plan. A valid output that the owner-run parity refuses
    is reported as "does not match its owner runs: …". One where the parity could not be
    checked, and the isolated guard refuses, is reported as "could not be checked against
    its owner runs (…), and differs in a configuration from that configuration's own
    lowering". Without the plan, the messages say "owner-run selection is not
    implemented". `Pipeline.Tests` and `stitch.py` pin the forms exactly.
  - **A valid combined output is not a correctness claim.** It is accepted only when two
    further checks pass:
    1. a syntactic heuristic (`Pipeline.heuristicAdmits`, not a checked criterion) admits
       it. It admits a module where no name is declared twice with different headers
       (`distinguishedDuplicate`, comparing `declHeader`s with locations erased; type
       definitions, imports and globals with an inferred type are never compared), or a
       single top-level conditional with no nested or statement-level conditional and a
       then-branch some configuration selects. Header equality is an **unproved
       acceptance filter**, not a guarantee that a use is typed alike whichever
       declaration is selected;
    2. the explicit acceptance guard (`Pipeline.checkStitchedCommuting`) holds: in
       every configuration, the combined output with its `(@if …)` resolved encodes to
       the same binary as that configuration's own isolated lowering, without the
       synthesized declarative segment. The same pass resolves each configuration once,
       for validation and for the comparison; at the 4096-configuration cap, 12
       independent guards compile in about 1.1 s. This is a **comparison policy, not
       semantic equivalence**. Any byte difference refuses the module, including one
       from field order or an encoding choice rather than a different declaration.
       The segment removed is exactly the one `Lower.synthesizedFields` appends
       (unnamed, `(ref func)`, `.declare`), and only from the isolated side
       (`withoutSynthesizedDeclare`). Wax source has no declarative segments
       (`ElemMode` is `passive` or `active`), so no user segment can be removed.
       Upstream emits that segment for a module without conditionals and omits it for
       one with conditionals, so an isolated lowering has it and the combined output
       does not. The guard catches an import in a branch, which
       `branchScope` does not shadow (`h() -> &?any` defined in the then-branch,
       `import … fn h() -> &?eq` in the else-branch, whose `f` does `let y = h()`). That
       module had been accepted with `(local $y anyref)` where upstream gives `eqref`.
       Even so, the guard shows agreement with the isolated lowerings, not with
       upstream's stitched output; that also needs upstream's output to commute, which
       `stitch.py` checks on its fixtures only.

  Otherwise the module is **unsupported**, with the reason. Passing stitched validation
  does not show faithful branch selection. Example: upstream's primary run skips an
  inconsistent then-branch returning `&?any` and types `let y = h()` with the
  else-branch's `&?eq`; the then-first union types `y` as `anyref`, which validates
  too, but the output differs. **Open** (when this was written): owner-run selection.
  The owner plan below now covers boolean conditions at field and statement level.

  Measured against the reference, these rules cost the following, compared with
  `main` at #8145:
  - five sources upstream rejects through its stitched output are unsupported in every
    mode (`fn_sig`, `glob`, `alias_arith` and two variants);
  - two sources upstream accepts in Wax WAT (`siblings`, `inner`) are unsupported in
    `--desugar` and `-f wasm` too, where upstream refuses to emit them. Their combined
    output is invalid, and that case is reported before the refusal.

  The one change in the other direction: the import-branch module, accepted with the
  wrong local type before, is unsupported. No verdict differs from the reference other
  than as an explicit unsupported.

  **Owner plan, first slice** (`Conditions.plan`, `Lower.OwnerScopes`). The plan is
  upstream's `Cond_plan`, ported over field-level conditionals identified by source
  span:
  - Phase A: a queue of seeds from `true`. A run takes the then-branch when it is
    satisfiable, and queues the other side when nobody owns it or has it queued.
  - Ownership: the first run selecting a branch owns it.
  - Phase B: forced runs for dead branches, outermost first.

  Satisfiability is decided over the enumerated configurations. Seeds are deduplicated
  by the configurations they hold, which agrees with upstream's hash-consed, reduced
  BDDs for boolean variables. The representative configurations are only an oracle
  for satisfiability and seed identity. **Owner priority is the plan's**: run order,
  then-preference and ownership follow `Cond_plan`'s phases, not the order of the
  deduplicated configurations. Branch identities are the conditionals' source spans
  (the field's span, or the `#[if]` instruction's), used as keys only.

  A case where the two orders differ is pinned in `Pipeline.Tests`
  (`cond/owner/primary_then.wax`): `#[if(p)]` with `h` returning `&?any` and `&?eq`,
  then outside code `let y = h()`.
  - The first configuration enumerated takes the else-branch (`p = false`).
  - Run 0 takes the satisfiable then-branch. Lowered with the plan's scopes, `f` types
    `y` as `anyref`, as `wax` v0.3.0's stitched output does.
  - The pipeline still refuses the module. The acceptance guard compares with the
    isolated `p = false` lowering (`eqref`), and upstream itself does not commute
    there: it is the first `REFERENCE_NONCOMMUTING` entry in `stitch.py`. The guard is
    conservative exactly where upstream's stitched output differs from its own
    specialization.

  The verified domain is the plan unit tests and the end-to-end fixtures.
  `separate` and `import_branch` were the first supported comparisons. Accepted
  statement-level fixtures (`siblings`, `inner`, the `height` family) show matching
  output, not that per-owner stack state is replayed (it is not; see below).

  With the plan, the code outside branches is typed in the environment of the primary
  run's selection (the declarations of the branches run 0 selects), and each branch in
  its owner run's. **Owner globals**: every global is recorded with the field-level
  branches enclosing it (`FieldState.defined`, `FieldCtx.path`). In a scope whose run
  has selection σ, the visible globals are σ's imported globals followed by the globals
  defined so far on branches σ takes (`ownerGlobals`). The enclosing run's running list
  is not used, and after a conditional the list is recomputed for the current run's
  selection. Against `wax` v0.3.0, this turns three fixtures that were unsupported into
  comparisons, with upstream's tokens in order:
  - `global_import`: a global imported in an else-branch;
  - `global_select`: reference-typed globals per branch, used under a later guard;
  - `global_inferred`: globals inferred as `i32` and `f64`, each used under a guard its
    owner selects.

  **Owner replay** (`Elab.Config.replay`). In owner mode, a function body holding
  statement-level conditionals is elaborated **once per run** that owns one of its
  branches, and last by the run owning the function's scope. All the elaborations share
  one inference store. Upstream types each run of its plan the same way:
  - each run uses the module environment of its own selection, and elaborates only the
    side it selects at each statement-level `#[if]`. Its stack, locals and
    definite-initialization state therefore follow its own path through the ordinary
    code;
  - a run records the typed content of each branch it owns (`State.replayed`);
  - the unselected side of each `#[if]` is the recording its owner run made. Runs are
    replayed in decreasing order: inside a recorded branch, a nested branch's owner is
    never earlier than the enclosing branch's.

  Replay fails closed:
  - a run replayed before the lowered one may find no recording yet for a side outside
    the branches it owns. It leaves a placeholder, and never records a branch holding
    one;
  - the lowered run requires every recording ("no owner-run elaboration recorded for a
    branch");
  - a run reaching a statement it has no decision for is reported ("a run replays past
    a conditional it does not reach");
  - an owner environment that cannot be built is an error.

  `Pipeline.Tests` pins all three by driving `Lower.lowerModule` with broken owner
  scopes. Every run's body is checked to its end (`elabFuncWith`, unchanged: a
  Fragment-lane proof, `FragmentLowerScalarEntry`, unfolds it). The one exception is a
  run that is not lowered and is one of Phase B's forced runs (`Plan.forced`, carried
  as `OwnerScopes.forced`). Its path may be inconsistent and end with any stack, as
  upstream types it, so it is elaborated by `elabFuncForced`, which separates the body
  from its finalization:
  - it elaborates the body as `elabFuncWith` does, and an error there fails the run and
    the lowering;
  - then it runs the finalization (`finishFunc`, the same code as `elabFuncWith`'s tail:
    the stack height, the value types, a divergent last block's typing), and only a
    failure there is caught, keeping the state after the body.

  Against `wax` v0.3.0, the type-divergence fixtures, unsupported before, are accepted
  with upstream's tokens in order and compared per assignment:
  - `stack_consumer`: a consumer owned by the non-primary run, entered with that run's
    `i64` (`i64.add`);
  - `stack_eqtype`: equal heights, `i32`/`i64` (`i32.add` / `i64.add`);
  - `stack_eqtype_consume`.

  Every output accepted before (`siblings`, `inner`, the `height` family, the `init`
  and `stack_samevalues`/`stack_nested_owner` fixtures) is byte-identical: 864 runs
  against `main` change only these three fixtures and their copies. Replay replaces the
  earlier per-branch environment switch (`branchEnv`) and the selected-exit rule for
  unequal heights; outside owner mode the combined elaboration is unchanged
  (falling-through exits of unequal heights are not lowered yet, and incompatible types
  fail the join).

  **Branch-entry evidence** from before replay, still accepted with upstream's tokens in
  order and compared per assignment. It is stated for these fixtures only, not as a
  general boundary:
  - `init_complement`: definite initialization assigned under complementary guards;
  - `init_correlated`: assigned under `a`, read under a correlated `a`;
  - `stack_samevalues`: same-type stack values of different heights;
  - `stack_nested_owner`: nested guards owned by different runs.

  **Rolling globals in replay.** Each replayed run other than the scope's sees **its own
  selection's globals**: its imports, then the globals defined so far on the branches it
  takes. It does not see the scope's list. `rollingGlobals` is the pure filter shared
  with the field-level scopes. It takes the imports from the environment already
  collected for the selection, so each selection is collected once, and a collect
  failure is still reported naming the run. Against `wax` v0.3.0:
  - `cond/owner/replay_globals`: `g: i64` under `p`, `i32` otherwise, read in a statement
    `#[else]` owned by the `not p` run;
  - `replay_globals_inferred`: `g` inferred `i32`/`f64`.

  Both were unsupported before and are accepted with upstream's tokens in order,
  compared per assignment. `replay_import` pins that a replayed run reads its own
  selected import (`import "env" const g: i32` in the else-branch). Fixtures are the
  evidence; no general theorem is claimed.

  **Globals defined later** (a fix outside conditionals). Upstream lets a function body
  read a global defined after it (`fn f() -> i32 { g; }`, then `const g: i32 = 1;`),
  while an initializer sees only earlier globals. The full compiler rejected the first
  ("unbound variable `g`"). `Lower.lowerModule` now runs two passes, as upstream types
  every global before any body:
  - the first types the globals only, in order, skipping function bodies;
  - the second lowers everything, and a function body sees all globals. With owner
    scopes, those are its run's rolling globals over all definitions; otherwise the
    running list, then the later ones. Replayed runs likewise see later globals.

  **What the prepass does.** The first pass (`globalsOnly`) runs `lowerFields` over the
  whole module, in source order, skipping only function bodies. Every other field is
  lowered: globals, types, aliases, tables, memories and their data, segments, tags,
  imports and conditionals. Each initializer, offset and segment item sees the globals
  before it. The second pass lowers everything again, functions included; only the
  first pass's globals (with their branch paths) carry over. Non-function fields are
  therefore lowered twice, and the extra work is small.

  The order of errors follows from this, and it is upstream's: upstream types every
  non-function field's roots (rank 0) before any function body (rank 1). So an error in
  a field root is reported before an error in a function body, even when the function
  comes first in the source. `stitch.py` (`REJECTED`, `precedence_roots_1` to `_5`) pins
  five cases against `wax` v0.3.0: a data offset, a global initializer, a struct
  initializer and an element offset after a failing function, and a failing global
  before one. In each, both compilers report the field root's error. Restricting the
  prepass to globals alone would put the data and element errors after the function's,
  against upstream, so the prepass keeps every non-function field.

  **Function visibility and initializer order are distinct rules.** Only function bodies
  see later globals. Initializers are unchanged and see only the globals before them,
  annotated or inferred: `const a: i32 = b;`, `const a: i32 = b + 1;` and `const a = b;`
  before `b` are all rejected, as upstream ("The variable 'b' is not bound").
  `Pipeline.Tests` pins:
  - `wax` v0.3.0's bytes for a function before an annotated global, and for one before
    an inferred global (`const g = 2.5;`);
  - the three initializer rejections.

  `stitch.py` compares three guarded forward cases:
  - `later_global_guarded`: a later global under a guard;
  - `later_global_inferred_guarded`: `g` inferred `i32` or `f64` per branch, defined
    after the function that reads it under the matching guard;
  - `later_global_same_name`: the same name and type in both branches.
  - `later_global_differing_types`: `g: i64` under `p`, `i32` otherwise, defined after two
    functions that each read `g` under the guard selecting its own type.

  That last fixture exposed a replay flaw, now fixed. A run that is not lowered was
  elaborated without the end-of-body check, so a trailing literal it owned (`0;` in
  `f`'s `#[else]`, owned by the `not p` run) took `i32` instead of the function's `i64`.
  Such a run is now checked to the end of its body. Only a forced run (Phase B, whose
  path may be inconsistent, such as `height`'s run 1) falls back to the partial
  elaboration when that check fails; the `tryCatch` wraps the finalization alone.

  As first merged, the fallback was broader than this text. It retried any run that was
  not lowered, Phase A runs included, and its `tryCatch` wrapped the whole `elabFuncWith`.
  The retry is now limited to the plan's forced runs, and any other run's failure is the
  lowering's error. For forced runs it covers the finalization only. (Before, a body
  error was repeated by the fallback's identical body elaboration, so only the end could
  differ; that now holds by construction.)
  - Across the owner and conditional fixtures and 107 further sources, the narrowed
    retry gives the same combined lowering as the broad one in every case but one.
  - The fixtures that need the retry are `height`, `height_consume`, `height_nested`,
    `stack_nested_owner` and `stack_samevalues`. In each, the run that needs it is a
    forced run.
  - The exception is a Phase A world that leaves two values, a module upstream rejects.
    The broad retry lowered it; now the combined lowering fails. The pipeline rejected
    it before and still does, through the per-configuration check.
  - `Pipeline.Tests` pins `height`'s forced run, the fail-closed result with no run
    forced, and that exception.

  In owner mode, a
  function's rolling globals now use the imports its scope collected when it was
  entered (`FieldCtx.scopeImports`), with no module-wide collection per function.

  **Replay covers function bodies only.** A statement-level conditional cannot reach a
  global initializer from Wax source in either compiler. A bare `#[if]` there does not
  parse ("Expecting 'import' or an identifier" upstream, "Expecting an attribute name"
  here). A block holding one parses but is not a constant expression ("Only constant
  expressions are allowed here" in both, in every configuration). `stitch.py`
  (`REJECTED`) pins three such sources: the reference's error and the candidate's exact
  line, without `-D` and under every assignment. Should one reach the lowering in owner
  mode, it is reported ("a conditional in a global initializer under owner scopes"),
  never elaborated across runs. `Pipeline.Tests` reaches that guard directly by
  lowering the parsed `do`-block source under owner scopes. The guard fires there; the
  same AST lowered without owner scopes gets the constant-expression rejection. An owner run's environment that cannot be collected is
  reported naming the run ("the environment of owner run N cannot be collected"), and
  `Pipeline.Tests` pins that message.

    `Pipeline.ownerScopes?` uses the plan only where it is modelled:
  every variable boolean, conditionals only at field level, in function bodies and in
  global initializers (`condsInOtherInitializers` excludes tables, segments and memory
  data), and Phase A within the 4096-run limit. A planned module needs no
  header heuristic. It is still accepted only when the combined output validates in
  every configuration and passes `checkStitchedCommuting`; a failure stays
  unsupported. Where the plan applies it must be **complete**: a branch without an owner
  run is reported exactly ("the owner plan leaves the … branch at … without an owner
  run"), and the lowering never falls back to `branchScope` for it. Phase B makes this
  unreachable on the fixtures: branches nested in a dead branch are owned by successive
  forced runs (`cond/owner/dead_nested.wax`, three runs, pinned in `Pipeline.Tests`).

  End to end against `wax` v0.3.0, the correlated fixtures `separate`, `inconsistent`
  (a dead then-branch owned by a forced run), `subtype` and `import_branch` are now
  accepted. They were unsupported before. Their unresolved Wax WAT has upstream's token
  sequence, in order, dead branch included, and `stitch.py` compares their resolved
  outputs per assignment.

  **`Body` items** (statement-level conditionals). `Conditions.items` adds upstream's
  `Body` items: a function body at rank 1 and a global initializer at rank 0. Each
  holds its statement-level `#[if]`s in source order (`instrChildren`), keyed by the
  instruction's span. A run decides the field-level conditionals first, collecting the
  bodies of the branches it enters. It then decides the collected bodies' conditionals
  in rank order (stable), with the same assumption, as upstream's `walk` does. The rank
  ordering is checked **by source review only** (against upstream's `walk` and
  `Typing.plan_shape`). Neither parser accepts a statement-level `#[if]` in an
  initializer ("Expecting 'import' or an identifier" upstream, "Expecting an attribute
  name" here), so no rank-0 body with a conditional can be written in Wax source, and no
  fixture exercises the order.

  Each branch of a statement-level `#[if]` is now elaborated by owner replay (above). With this, `siblings` and `inner` are accepted with upstream's output:
  - `siblings` gets `i64.add` under `$p` and `i32.add` in the else-branch;
  - `inner` gets `i32.add` under `not $p`.

  They were unsupported before. Their unresolved Wax WAT has upstream's token sequence
  in order, `stitch.py` compares them per assignment, and their plan is pinned (two
  runs, owners `[0, 1, 0, 1]` for `siblings`). In `--desugar` and `-f wasm` they now get
  upstream's refusal instead of unsupported. Not covered:
  - conditionals in other initializers;
  - string and version variables;
  - the shared stack and local state of statement branches (above);
  - an exact diagnostic path for upstream's stitched-output rejections (`fn_sig`,
    `glob`, pinned gaps).

  As upstream does for such modules, no declarative
  element segment is emitted. Type definitions and imports may sit in branches: a
  branch's types shadow the others' while it is lowered, and imports are reordered as
  upstream's `reorder_imports` does (`Lower.reorderGuarded`). When an import follows a
  definition it does not exclude, the fields are flattened into guarded leaves, imports
  moved first, and runs with the same guard re-wrapped in their `(@if …)` nodes.
- **Printing.** `Pipeline.compileWat .wax` prints `(@if …)` through #7744's renderer.
  `.plain` and binary output give upstream's refusals, after the configurations are
  type-checked, so a configuration's type error comes first, as upstream reports it.

**Module-wide annotations and segments.** The evidence comes in three parts, kept apart
because they show different things.

1. **Non-conditional segment ordering (a fix, not branch coverage).** Data and element
   segments, and a memory's data, are lowered in source order with the globals declared
   so far, as upstream types them. The following are compared with `wax` v0.3.0, with
   `-f wasm` byte-identical:
   - a top-level `data d @ m[g]` before `const g` is rejected ("The variable 'g' is not
     bound."), which the full compiler used to accept;
   - an earlier imported global (`import "env" const base: i32;`) or defined global is
     accepted, as an offset at top level and in a branch.
2. **Segments in unresolved branches.** These were run without `-D`, and with `-D p` and
   `-D p=false`, in all three modes. The source has an imported and a defined global
   before the segments, branch `data` with an `#[else]`, and a guarded `elem` using the
   defined global.
   - Every verdict agrees, and every accepted `-f wasm` output is byte-identical.
   - The WAT differences are layout only: the flat global initializer and the elem
     `(item …)` form.
   - A global defined in the branch before the segment is in scope. One defined after
     it is unbound in every mode, except with `-D p=false`, which drops the branch.
3. **`#![module]` and `#![feature]` in a branch.** The check
   (`Pipeline.annotationInConditional`, upstream's misplacement scan in
   `apply_declared_features`) runs on the module **after** `-D` specialization, as
   upstream's does. It is not a check on the source as written:
   - A branch `-D` selects is spliced into the top level, so its annotation is a
     top-level one and applies. The module name is used (`(module $x …)`), and a feature
     name is resolved ("Unknown feature 'stack-switching'").
   - A dropped branch is gone.
   - With contradictory guards (`#[if(p)] { #[if(not(p))] { … } }`), a fully resolved
     outer guard drops the inner branch (accepted with `-D p` and with `-D p=false`).
     Left open, the misplacement is reported, also with only an unrelated variable
     defined.
   - With nested guards and only `-D p`, the inner `#[if(q)]` stays open and is
     reported. `-D p -D q` applies the name.
   - Within a run, the misplacement is reported before any configuration is typed, so
     it comes before a type error elsewhere, earlier or later in the source. That holds
     in `-f wat` and `-f wasm`.

   Eight sources were run with six `-D` settings in two modes (96 runs), all agreeing
   with `wax` v0.3.0. Accepted outputs are byte-identical.

These sweeps do not exercise owner-run selection, so they say nothing about the
diagnostics or outputs of modules whose stitching may differ from upstream's. Those stay
unsupported and open (see the lowering paragraph above).

The driver follows the reference's command line: `-f wat` is Wax WAT, and `-f wat
--desugar` is plain WAT. The conformance run compares plain WAT, so it passes
`--wat-arg=--desugar`.

**Nested reorder (#8113 follow-up).** The source has an unconditional `fn u`, then
`#[if(a)]` holding an inner `#[if(b)]` (an import and a function) with `#[else]` (an
import and a `const`), an import and a function, then a surviving outer `#[else]` (an
import and a function). It was run without `-D`, and with `-D a`, `-D a=false`, `-D b`,
`-D b=false`, `-D a -D b=false` and `-D a=false -D b`, against `wax` v0.3.0. A second
source put the definitions before the imports in every branch.
- Every run is accepted by both.
- Each import leaf moves first under its full guard path, opposite-branch paths keep
  their contents, and the token sequence is the same as upstream's in every `-f wat`
  run.
- Six of the fourteen `-f wat` runs (those without the global) and every fully resolved `--desugar`/`-f wasm`
  run without the global are byte-identical; `-f wasm` is byte-identical with the global
  too.
- The bounded difference is layout: the global's initializer is printed flat
  (`i32.const 0`, not `(i32.const 0)`), which happens for any global, conditional or
  not, and the guarded global's `(@if …)` is broken across lines. That belongs to the
  text printer, not to reordering.

Across the earlier conditional fixtures, the fully resolved outputs were compared in
order. These are the `--desugar` outputs, one for every assignment of each fixture's
boolean variables. All 184 runs both compilers accept print the same module after
`wasm-tools parse | wasm-tools print`, an order-preserving normalization of folding and
layout; an empty output counts as `(module)`. Unresolved Wax WAT is compared in order
only by `stitch.py`: each compiler's output is resolved per assignment, then normalized
the same way. The nested reorder token sequence above is a separate, ordered result.
Token multisets, which an earlier version of this section cited, ignore order and are
not evidence of equal output.

**The configuration model** (`Conditions`) follows upstream's `Cond_solver`
(`src/lib-wasm/cond_solver.ml`) and its exhaustive `Cond_plan`. The atoms are:
- **boolean variables**;
- **string variables** compared by `=`/`!=` with constants (an equality theory: a value
  equals at most one constant, or none);
- **version variables** compared by any order with constants (a linear-order theory
  that knows only the constants' order, so it is dense);
- `=`/`!=` between two boolean sub-conditions (`iff`/`xor`).

Anything else is ill-formed and rejected with upstream's message: an ordered string
comparison, a variable used at two kinds, a literal as a condition, or another
comparison.

A configuration assigns each variable a **region**:
- a boolean: its value;
- a string: one of its constants, or "other";
- a version with `n` distinct constants: one of `2n + 1` regions (each constant, the gap
  below each, the gap above the last).

At the level of atoms:
- **Checked:** every value lies in a region that compares with each constant as the
  value does. So the combinations cover every assignment, including gaps with no integer
  inside (`v > (1, 0, 0) && v < (1, 0, 1)`) and the region below `(0, 0, 0)`, which
  upstream explores. No `-D` value is needed: the configuration rewrites each condition
  to `.and []` or `.or []`.
- **Argued, not checked:** every combination is also consistent for upstream's solver.

Combinations are not upstream's runs. `Cond_plan` makes one run per reachable side of
each conditional, deduplicated by seed. Here one combination is kept per distinct vector
of guard outcomes over every open condition, reachable or not. That vector decides the
specialization, but its count is not shown to equal upstream's run count.

The conditions themselves are collected by the same traversal that applies a
configuration (`Conditions.mapModuleM`, `collect`/`apply`): conditional fields, attribute
guards and statement guards, at any depth (`occModule` states exactly which).

The model replaces the previous truth-assignment enumeration with its 8-variable cap.
One direction is checked (`Conditions.Thms`):
- `version_region_complete`: every version value lies in a region of
  `versionRegions cs` that compares with every constant as the value does;
- `string_region_complete`: the same for strings and equality.

So the enumeration misses no assignment of values. This is also checked for whole
conditions, with `eval` and `scan` now structurally total:
- `wellFormed_of_scan`: the conditions the pipeline scans are `WellFormed` against the
  variables it collects (kinds, and the constants each variable is compared with);
- `eval_complete`: for a `-D` assignment giving every scanned variable a value of its
  kind, some numbered combination makes `Preprocess.evalCond` fold every well-formed
  condition, without a diagnostic, to that combination's `eval`;
- `configurations_complete`: after a successful exploration, a kept representative does
  so for all the scanned conditions at once;
- `eval_congr`: `eval` reads only the regions of the condition's variables, the interface
  for a sound partial evaluation (the pruned search of the bounded exploration).

For the bounded search's partial evaluation (`Conditions.Bounded`, `evalPartial`, now
structurally total): `evalPartial_sound` shows a known value holds in every
lookup-preserving extension (`Config.Extends`), with no hypothesis on the variables.
`evalPartial_complete` and `fixedOutcomes_decode` show every numbered combination fixes
every scanned outcome (the scanned-variable hypotheses are used here). These are
ingredients of the pruned search's exactness, not that exactness.

Partial assignments, which leave conditions residual, are not covered. The converse, that upstream also
explores every combination (including integer-free gaps, since its `Leq` theory is
dense), rests on the theories' definitions and on the differential below.

**Value conditions, compared with `wax` v0.3.0** in `-f wat`, `--desugar` and `-f wasm`:

| module | `wax` v0.3.0 | full compiler |
| --- | --- | --- |
| `target = "wasi"` / `target = "web"` guards | `-f wat` accepts | accepts, byte-identical (also with `-D target=wasi`) |
| a call to `f` defined only under those two | rejected (unbound when neither) | rejected |
| `target = "wasi"` / `target != "wasi"`, the second ill-typed | rejected | rejected |
| `v >= (5, 1, 0)` / `v < (5, 1, 0)`; `v = (2, 0, 0)` / `!=` with a call | accepts | accepts, byte-identical |
| an ill-typed branch under `v > (1, 0, 0) && v < (1, 0, 1)` (no integer inside) | rejected | rejected |
| under `v < (0, 0, 0)` | rejected | rejected |
| under `all(debug, target = "wasi", v >= (2, 0, 0))` | rejected | rejected |
| `-D` resolving some variables (`debug`, `debug=false`, `target=wasi`, `target=web`, `v=1.2.3`, `v=1.2.2`) of a mixed module | the verdicts of each | the same verdicts |
| a statement guard `v >= (1, 0, 0)` | accepts | accepts, byte-identical |
| `target` used as a string and a boolean | "Variable $target is used with inconsistent types." | the same error |
| `target < "wasi"` | "Strings can only be compared with = or <> in a condition." | the same error |
| 10 independent guards, the last ill-typed (1024 configurations) | rejected | rejected |
| 13 independent guards (8192) | accepts with a truncated-coverage warning | **unsupported** (resource exit) |
| one conjunction of 13 variables (8192 combinations, two guard outcomes) | accepts; a type error inside rejects | the same (explored), WAT byte-identical |
| one conjunction of 19 variables (524288 combinations) | accepts | **unsupported** (enumeration budget) |
| `target = "wasi"` nesting `target = "web"` (inconsistent path), ill-typed inside | accepts | **unsupported** (combined lowering) |

**Scope.** This is a subset of the conditional-compilation work, not the closure of C2.
These forms are reported as unsupported, never approximated:
- two resource exits: more than 262144 region combinations to enumerate (for example
  19 variables in one conjunction), or more than 4096 distinct guard outcomes (13
  independent guards). Upstream stops Phase A of its plan after 4096 runs and warns
  (Phase B's forced runs are not counted). These exits are not at
  the same point: a module with many variables but few runs, such as the 19-variable
  conjunction, is accepted upstream and reported here. 13 variables in one conjunction
  (8192 combinations, two outcomes) is explored, as upstream explores it. Region
  combinations are not upstream's owner runs; the budget bounds the raw enumeration and
  stays explicit. A pruned symbolic guard search could reach the 19-input conjunction
  later. `tests/wax-full/text/stitch.py` (`LIMITS`, run by `make check`) checks all
  three cases against `wax` v0.3.0:
  - 13 independent guards: the reference accepts with its warning "Too many conditional
    configurations (over 4096); coverage was truncated.", and the candidate's exact
    outcome-cap line is checked;
  - the 19-input conjunction: the reference accepts without a warning, and the
    candidate's exact budget line is checked;
  - the 13-input conjunction: both accept, and the stitched outputs agree under the
    assignments compared;
- outside the owner plan (string or version conditions, or conditionals in other
  initializers), a statement-level `#[if]` whose branches leave stacks of different
  heights, or a value-leaving branch without `#[else]`. The combined elaboration has no
  run to choose a stack for. It is reported exactly (`Pipeline.Tests` pins the
  string-condition variant). With the plan, the owner stacks above apply;
- a module whose combined conditional lowering fails after each configuration
  type-checked (below; observed with contradictory guards).

**Owner-run parity (design: the standalone checker).** In owner mode, acceptance is to
move from isolated-`-D` byte equality to parity with the plan's runs. That applies only
to outputs whose owner-run provenance is complete. Outside owner mode the isolated check
stays, and every enumerated configuration is still validated, with invalidity and error
precedence unchanged.
- **Provenance** (`Pipeline.Provenance.Piece`): one piece per output field.
  - `leaf r`: neither a conditional nor a function holding a statement conditional.
  - `cond (owner, pieces) …`: each side's owner comes from the plan.
  - `func r nodes`: a `StmtNode` per statement-level `(@if …)`, each side with its owner
    and its nested nodes.
  - `hole`: off a run's chosen path.
- **Scopes from the plan.** A side's fields must belong to the side's owner, and a
  conditional's own node is compared against the enclosing scope's run.
- **References.** A run's reference lowering types its own chosen path; everything else
  is a hole. A hole may never stand for a piece that run owns.
- **`checkOwnerParity`** compares rendered Wax WAT: a field by itself; a function's code
  outside its statement conditionals (every side emptied) against the function's run;
  each statement side as its own shell (nested sides emptied) against its owner's
  reference, at the same address. An address is each level's node ordinal and side,
  stable through holes. Accounting is total. An uncovered field or node, a hole, a
  missing reference, a shape mismatch or a difference fails, with the reason. This is a
  comparison policy over rendered text, not semantic equivalence.
- **Tests** (`Pipeline.Provenance.Tests`): correct provenance passes, and so do two
  nested positives:
  - split owners inside one side, through a reference whose outer side is an emptied
    hole;
  - an owner's reference that differs only inside a nested side it does not own.

  Each of these fails with its reason:
  - a skipped piece;
  - a field attributed outside its plan scope;
  - a wrong side owner;
  - a `leaf` covering a conditional, or a function with statement conditionals;
  - a hole standing for an owned piece;
  - a missing run;
  - swapped contents;
  - a hole in the combined output;
  - a wrong statement-side owner, at the top level and nested;
  - a differing statement side, at the top level and nested;
  - a differing function outside its conditionals;
  - a missing nested node.

**Wired** (`Pipeline.lowerConditional`, owner mode only).
- **Provenance from the lowering.** `Lower.lowerModuleProv` returns the combined output
  with its provenance:
  - field-level sides with their plan owners;
  - functions with their statement nodes, built from the plan's own statement items;
  - every other emitted field as a `leaf` of its scope's run;
  - features and synthesized fields as the top level's run.

  It also says whether the provenance is **complete**. It is not when `reorderGuarded`
  would move a field (its own test, `reorderGuardedNeeded`, exact and without
  rendering), or when a field was emitted as a conditional the plan does not own (an
  attribute guard's `(@if …)` export, `then-only.wax`). Features and synthesized fields
  are not disqualified: they are covered as top-level pieces and compared field by field
  with the primary run's reference. The module's name is compared with that reference
  too.
- **References.** Each run's reference is the module lowered with `referenceScopes`
  (`partialRef`): the run's chosen sides lowered by it, every other side a hole (empty,
  not lowered), the top level the run's. The lowered run is checked to the end of its
  body, as in the combined lowering. A placeholder takes the place of a statement side
  that has no recording.
- **Labels anchored to the plan.** Before any reference is consulted, the owners the
  provenance records (`Provenance.ownerSequence`, in a canonical order: each
  conditional's then-owner, the owners inside it, then its else-owner and those inside
  that) must equal the plan's owners walked independently over the plan's own source
  items (`planOwners` over `Conditions.items`: field-level conditionals and each body's
  statement-level ones, in source order). The labels are therefore not trusted from the
  lowering's output alone; a provenance with a side owner other than the plan's fails
  (`Pipeline.Tests`, field-level and statement-level).
- **Shape anchored to the plan.** The vector fixes the owners in order but not the
  shape. These provenances all keep the same vector:
  - a parent with one child, and the same two conditionals recorded as siblings;
  - a then-nested conditional, and the same one recorded as the parent's absent else;
  - a function's statement conditional, and the same one recorded as a field-level
    conditional.

  The owner trees (`Provenance.ownerTree`, `planTree` over the same source items) keep
  what the vector drops: field-level and statement-level conditionals, each body's
  statement conditionals as a group, nesting, and an absent else apart from an empty
  one. They must be equal too, also before any reference is consulted. `Pipeline.Tests`
  pins each of the three tamperings above, with its vector unchanged, failing on shape.

  **Scope.** A global initializer's conditionals appear in the plan's items (a `.body 0`
  group) but have no provenance piece. They never reach the check: owner-mode lowering
  refuses them ("a conditional in a global initializer under owner scopes") before a
  provenance is formed. The compiler rejects such a module through the
  per-configuration lowering. Of the fixtures, `global_init_block` parses, and both
  compilers reject it with "Only constant expressions are allowed here";
  `global_init_bare` and `global_init_branch` do not parse. Were parity reached with a
  provenance lacking the initializer, the owner vector would differ first.
  `Pipeline.Tests` pins this path.

  **What this does not prove.** The trees name positions, not source conditionals: two
  sibling conditionals of the same shape and owners give the same tree in either order.
  Their labels agree either way. Which source conditional sits at each position is not
  checked by the trees, and nothing here proves it:
  - a `Piece` carries no source span;
  - `reorderGuardedNeeded` only detects upstream's import reordering (`reorderGuarded`),
    not any other change of order or identity;
  - a function's statement nodes are rebuilt from the plan's source items
    (`Lower.stmtNodes`). For statement conditionals the comparison is therefore source
    against source (their grouping per function), not evidence that the lowered
    output's statement conditionals are in source order.

  What the lowered text holds at each position is compared, as a policy over rendered
  text, by `checkOwnerParity`'s navigation against the run references. `Pipeline.Tests`
  pins the equal trees of two equal-shape siblings.
- **Hardened checks** (`checkOwnerParity`).
  - Every side present in the combined output is checked against its owner's reference
    even when it is empty: the owner must have lowered that side itself, with the same
    number of fields. A hole or a side attributed to another run fails, at every level
    (`descend`).
  - Statement navigation requires the reference to have selected every ancestor on the
    path.
  - Sibling count: before navigating to a statement side, the owner's reference must
    have the same number of statement conditionals as the combined output at that
    side's parent level. This rejects count mismatches (an extra or a missing sibling).
    It does not establish that an ordinal names the same node: an equal-count
    reordering passes it.
  - `Pipeline.Provenance.Tests` pins empty, foreign and ancestor cases.
  - `Pipeline.Tests` pins the plan-derived labels at the integration boundary: the
    provenance of `primary_then`, of each of its run references, and of `siblings`.
- **Decision.** Every enumerated configuration is first validated, unchanged, and keeps
  its invalidity and error precedence. Then:
  - provenance complete, every reference lowered (at most `parityRunBound`, 256 runs)
    and `checkOwnerParity` passing: accepted;
  - a parity failure: unsupported ("does not match its owner runs: …"), even where
    isolated equality would hold;
  - otherwise (incomplete provenance, too many runs, or a reference that cannot be
    lowered, such as a forced run on an inconsistent path): the isolated guard decides
    as before, so incomplete provenance never accepts by parity. Its refusal names why
    the parity was not checked ("could not be checked against its owner runs (…)").
- **`primary_then`** is accepted with the primary run's `anyref`. `stitch.py` shows
  exact parity with upstream's stitched output: its unresolved tokens in order, and its
  resolved stitched output per assignment, including `p = false`, where upstream's own
  `-D p=false` output (`eqref`) differs. That stays its `REFERENCE_NONCOMMUTING` entry.
  `EXPECT_UNSUPPORTED` is now empty.
- **Regression.** Against `main`, 885 runs change only `primary_then` and its copy, with
  no wrong verdicts. `Pipeline.Tests` pins:
  - parity passing for `primary_then`;
  - a tampered provenance failing it;
  - incomplete provenance and too many runs as not checked;
  - the reordered and attribute-guard shapes as incomplete.

**Stitched selection against specialization** (`tests/wax-full/text/stitch.py`, run by
`make check` with the pinned reference and `wasm-tools`). It runs thirty small
fixtures in `tests/wax-full/text/cond/owner/` with boolean guards. For every full
assignment ρ, the script resolves each compiler's guarded Wax WAT under ρ (expanding
type aliases, as `--desugar` does) and normalizes it through
`wasm-tools parse | wasm-tools validate --features all | wasm-tools print`. It then
compares the result with the module compiled independently with `-D ρ`.

Every invocation is checked before it is classified:
- each output path is cleared first, and a success must write a new output;
- a signal from either compiler, in any run, fails the script;
- the candidate must follow its documented contract: exit 0, or exit 1 with exactly
  one `unsupported (…)` or `error: …` line on standard error and nothing on standard
  output;
- the reference must exit 0 or 128;
- a parse, validation or print failure during normalization is a failure of its own,
  never a difference or a commutation result;
- without `-D`, the reference must accept every fixture outside `EXPECT_GAP`;
- a `-D` configuration both compilers reject must be pinned in `EXPECT_BOTH_REJECT`
  (empty now), and a stale pin fails.

The resource-limit fixtures (`LIMITS`) go through the same checks: their truncation
warning is read from the same classified invocation, and an unbalanced output is a
failure, not a crash of the script. `scripts/test_wax_text_stitch.py` (CI `helpers`)
pins this classification with fake compilers, for the fixtures and for `LIMITS`:
- a crashing candidate;
- a reference success without output;
- unbalanced output;
- exactly one reference invocation per `LIMITS` case, counted by a fake reference.

A fake `wasm-tools` checks that a successful but empty or whitespace-only
`wasm-tools print` is a normalization failure. These tests need no pinned binary.
Where the pinned `wasm-tools` is fetched, a real normalization error (an invalid
module) is checked too. The results:
- **The reference commutes on 65 of the 66 assignments** of the twenty-eight fixtures it
  accepts without `-D`: its stitched output, resolved, equals its `-D` compile. This is
  an observation on these fixtures, not a property of Wax or of upstream in general.
  The exception is listed with its reason in `REFERENCE_NONCOMMUTING`:
  `primary_then.wax` under `p = false`, where the primary run's then-preference gives
  `anyref` and the `-D p=false` compile `eqref`. The entry pins those contents
  (`(local $y anyref)` in the resolved stitched output, `(local $y eqref)` under `-D`),
  not only that the outputs differ. The script fails on an unlisted or stale entry, or
  one whose contents do not match.
- **Wherever both accept without `-D`, the candidate's resolved stitched output equals
  the reference's** in every assignment (64 comparisons on fixtures, counted from the harness output). Among `LIMITS`, only
  the 13-input conjunction is accepted by both and compared (two assignments). The other
  two are candidate resource exits and are not counted as common acceptance. Every
  `-D` output is equal. The unresolved Wax WAT itself has the reference's (`--unfold`) token sequence,
  in order, for all twenty-seven fixtures both accept without `-D`. The scan must consume the
  whole output: a character no token matches (a stray `;`) fails instead of being
  skipped. The scanner is fixture-scoped, and block comments `(; ;)` are not supported. That includes the dead
  branches no resolved configuration shows. A difference fails unless pinned in
  `UNRESOLVED_TOKEN_EXCEPTIONS`, which is empty.
- **One fixture the reference accepts is pinned as unsupported** (`EXPECT_UNSUPPORTED`):
  `primary_then`, refused by the acceptance guard where upstream does not commute
  (above). Owner replay made the three stack type-divergence fixtures (`stack_consumer`,
  `stack_eqtype`, `stack_eqtype_consume`) comparisons. The owner stacks made the stack-height fixtures comparisons, and the
  owner-globals change did the same for the imported-global gap. The owner plan's `Body` items made correlated siblings and the inner
  branch comparisons. The field-level owner plan earlier did the same for a separate
  guarded use, an
  inconsistent then-branch, the subtype case and an import branch comparisons. Two
  sources the reference rejects are pinned as gaps (`EXPECT_GAP`).

`stitch.py` cannot see a valid but different result, because the candidate refuses
those. `Pipeline.Tests` therefore checks the combined lowering **without** the gate
(`stitchedAt`, against `specializedAt`). Both sides must compile for a comparison to
count, as commuting (`commutesAt`) or as a difference (`differsAt`); two failures are
neither:
- For the subtype fixture under `p = false`, the resolved combined output types `y` as
  `anyref` and the `-D p=false` compile as `eqref`. The reference commutes there, so this
  is a selection that differs from upstream's and still validates.
- For correlated siblings, the combined output fails to commute only under
  `p = false`, the source of the false rejection.
- Every module the gate admits that was tried (nested reorder, duplicates with one
  header) commutes in every assignment.

Target validation is not weakened to accept these. Closing them needs elaboration that
follows upstream's owner runs: per-path elaboration state, or owner-run provenance for
each branch and for the code outside branches.

**One traversal for `collect` and `apply`** (`Pipeline.Tests`). The fixture mixes an
attribute guard, statement guards (one with an `#[else]`, one in a branch's function)
and nested field conditionals with an `#[else]`. In all eight configurations of its
three variables:
- `apply` rewrites exactly the collected conditions, in order, each to its value;
- specializing the rewritten module equals the front end's independent `-D`
  specialization;
- complementary configurations give different modules.

Two configurations are also pinned as plain WAT. This is a **finite regression** on one
fixture: it checks observable results in eight configurations and proves nothing about
other modules. The **structural lemma** is checked separately, for every module
(`Conditions.Thms`). `mapModuleM` is now a total structural traversal with the same
visit order, so the theorems are about the production `collect` and `apply`:
- `collect_eq_occModule`: `collect m` is `occModule m`, a total specification of the
  occurrence domain (every conditional field's condition, every statement `#[if]` guard
  the traversal reaches, every attribute guard except a module annotation's, in source
  order);
- `apply_eq_of_outcomes` (from `mapModule_congr`, `apply_congr`): equal outcome vectors
  over `collect m` give the same rewritten module, so `consumer_eq_of_outcomes` gives
  the same result in any pure consumer (specialization, lowering);
- `configurations_ok`: a successful exploration keeps, for every enumerated combination,
  a representative with its outcome vector; kept configurations are enumerated
  combinations with pairwise distinct vectors, at most `cap` of them;
  `apply_representative` combines the two;
- `configurations_budget` and `configurations_cap`: the budget exit fires exactly past
  the budget, and the cap exit only with `cap + 1` combinations of distinct vectors.

Not covered: parity of the representative count with upstream's runs, and the position
of upstream's truncation. (Whole-condition completeness is above.)

**The bridge to `-D`** (`Conditions.Thms`, `specialize_apply`, `specialize_representative`,
`frontEnd_representative`):
for a full assignment `env` of the scanned variables, a configuration agreeing with `env` on
every collected condition gives, through `apply` and
`specialize [("<configuration>", .bool true)]` (what `checkConfigurations` lowers), exactly
`specialize env m` (what `-D` gives), and a successful exploration keeps such a
configuration. It is proved from a structural lemma (`specialize_mapModule`): specialization
commutes with any rewriting the evaluator cannot tell apart on a collected condition.
The domain is `occUnwalkedModule m = []`: specialization (like upstream's
`Cond_specialize`) does not walk attribute values, data and element segments or table
initializers, which `collect` visits. There the two ASTs differ
(`Conditions.Bridge.Tests` pins one of each). Observed verdicts, not proved: `wax` v0.3.0
rejects all six fixtures under every `-D` (attributes on segments, non-constant offsets
and initializers, non-literal annotation values); the full compiler rejects the four
statement-`#[if]` fixtures but accepts guarded attributes on data and element segments
(#8272). An empty `env` and partial assignments are excluded. These are equalities of the
specialization stage's output (`frontEnd_representative` at the front end's own call),
not of the whole command line; the stitched output is not covered.

**Full `-D` compilation** (`DashD.Thms`): under the same hypotheses, and given that the
executable exhaustive exploration succeeds, specialization leaves no open condition
(`Conditions.Thms.specialize_full_resolves`). So `compile` and `compileWat` take their
no-conditional branch on exactly the module a kept configuration gives through `apply`
and specialization: `compileWat` is the ordinary `toWat` (lowering, rendering) on it, and
`compile` the ordinary `toOutput` (lowering, resolving, validating, returning an
`Output`) followed by binary encoding (`compile_full`, `compileWat_full`). Not claimed:
that the lowering `checkConfigurations` stores for that configuration is the one `-D`
computes, or that its cache hits are correct. The cache compares modules with the derived
`BEq` of the nested syntax, an opaque constant (#8290). `DashD.Tests` checks that
agreement on fixtures only (`.wax` and `.plain` WAT, and binary bytes).

**Partial `-D`** (`Conditions.Thms.evalCond_compose`): the evaluator under `e₁ ++ e₂`
equals the evaluator under `e₁` followed, on a residual condition, by `e₂`, for disjoint
bindings of the scanned variables' kinds and well-formed conditions; no diagnostic
arises. An overlap and a wrong-kind binding under a short-circuit are witnesses against
the law (`Conditions.Defines.Tests`). For whole modules,
`specialize_compose_fields` proves `specialize e₂ ∘ specialize e₁ = specialize (e₁ ++ e₂)`
at exact `Module Loc` equality on modules whose only conditions are field-level guards
(`FieldGuards`), and `specialize_compose_stmts_ok` extends it, with every step's success, to
statement-level `#[if]` in function bodies and global initializers (`StmtGuards`: every
`#[if]` in a statement position, `OkStmt`/`OkOperand`, since the walk splices statement
lists but rejects an `#[if]` operand); `specialize_compose_attrs_ok` states it on a profile
allowing guarded attributes (`AttrGuards`: `FieldWalkOk` for every field `specField` walks; data and
element segments, memory data, table initializers and attribute values are outside the
walk and returned as they are by both passes). The profiles nest, `FieldGuards ⊆ StmtGuards ⊆ AttrGuards`, strictly at the last step
(`stmtGuards_attrGuards`, `exAttrModule_not_stmtGuards`). Idempotence of `specialize e` under the same
well-kinded bindings is proved on `FieldGuards` (`specialize_idem_fields`, from the
residual fixed point `evalCond_idem`) and on `StmtGuards` (`specialize_idem_stmts`, the
same traversal as composition instantiated with one binding list) and on `AttrGuards`
(`specialize_idem_attrs`, likewise); positions outside the walk (data and element segments,
memory data, table initializers, attribute values) are returned as they are by both passes.
Under the same well-kinded bindings, `specialize e` maps `AttrGuards vs` into itself
(`specialize_attrGuards`): a residual guard is well-formed and non-literal
(`evalCond_residual_wf`), a decided statement `#[if]` splices a statement list into a
statement list, a decided conditional field splices a branch already in `AttrGuards`, and
residual statement `#[if]`s, conditional fields and attribute guards keep their specialized
branches and residual guards. Positions outside the walk are left unchanged and outside the
theorem's guard requirements. Nothing is claimed without the kind premise, and closure of
`StmtGuards` or `FieldGuards` is not stated. A checked instance: `b := true` on
`exAttrModule` splices `f`'s decided statement branch, keeps `f`'s `export` with the
residual guard `a`, drops `g`'s `export`, and gives exactly `exAttrSpecialized`, which is
in `AttrGuards exVars` (`exAttrModule_specialized`, `exAttrSpecialized_attrGuards`).

**`apply`** (`Conditions.mapModuleM`): a separate traversal from `specialize`, whose
`specField` walks a module annotation's attributes with `specAttrs`. Guards on a module annotation's
attributes are not visited by `apply`, which leaves them unchanged. No source can write one: upstream's inner-attribute
grammar (`parser.mly` 877–883) has no guard, `Parse` matches it, and both reject
`#![module = "m", if(a)]` (`Conditions.Traversal.Tests`). Instruction-hint guards are
dropped by both parsers (upstream `hint_of_attr`). The visit order is pinned against the
previous `partial` traversal by nested fixtures (`Conditions.Traversal.Tests`).

**Diagnostic precedence and reachability**, differential-checked against `wax` v0.3.0 in
all three modes: `-f wat`, `-f wat --desugar` and `-f wasm` (`Pipeline.Tests` pins one
row of each kind):

| module | `-D` | `wax` v0.3.0 (all three modes unless noted) | full compiler |
| --- | --- | --- | --- |
| `#[if(debug)] { fn helper() -> i32 { 1.5; } }` | none | type error in all three, before any refusal | type error in all three |
| nested `#[if(a)] { #[if(b)] { ill-typed } }` | none, or `b=true`, or `a=true` | type error | type error |
| the same | `a=false` | accepts: nothing remains | accepts, same tokens (`-f wasm` byte-identical) |
| the same | `b=false` | `-f wat` accepts; `--desugar` and `-f wasm` refuse (the outer `#[if(a)]` survives, empty) | the same |
| `#[if(all(a, b))] { ill-typed }` | none, `a=true`, `b=true` | type error | type error |
| the same | `a=false`, `b=false` | accepts | accepts |
| `#[if(any(a, b))] { fn g }` and an unguarded `h` calling `g` | none, `a=false`, `b=false` | unbound `g` | unbound `g` |
| the same | `a=true`, `b=true` | accepts | accepts; `-f wat` byte-identical, `-f wasm` byte-identical |
| two separate `#[if(a)]` fields, the second using the first's `g` | none | `-f wat` accepts; the others refuse | the same, `-f wat` byte-identical |
| **contradictory guards**: `#[if(a)] { #[if(not(a))] { ill-typed } }`, `#[if(all(a, not(a)))] { ill-typed }`, and a mix with a well-typed sibling | none | reference: `-f wat` **accepts** and prints the ill-typed function as written; `--desugar` and `-f wasm` refuse | Lean: `-f wat` **unsupported** ("combined conditional lowering failed after each configuration type-checked"); `--desugar` and `-f wasm` refuse as upstream |
| **owner stitching, correlated siblings**: `h` returns `i64` under `p` and `i32` under else; `f` has `#[if(p)] { _ = h() + 1; } #[else] { _ = h() + 1; }` | none; `-D q` | reference: `-f wat` **accepts** | Lean: accepts with the owner plan's `Body` items; upstream's tokens, in order (#8128: unsupported; before that, a wrong rejection) |
| **owner stitching, inner branch**: the same `h`, with `#[if(q)] { fn f() { #[if(not(p))] { _ = h() + 1; } } }` | none; `-D q` | reference: `-f wat` **accepts** | Lean: accepts with the owner plan's `Body` items; upstream's tokens, in order (before: unsupported, and before #8128 a wrong rejection) |
| **inconsistent primary then-branch**: `#[if(all(p, not(p)))]` `h: i64`, else `h: i32`, then `h() + 1` returned as `i32` | none; `-D q` | reference: `-f wat` **accepts** (the primary run takes the else branch) | Lean: accepts with the owner plan; the same Wax WAT tokens, in order |
| **single conditional, outside use**: `memory m: i64` under `p`, `i32` under else, then `fn f() -> i32 { m.size(); }` | none; `-D p`; `-D p=false` | reference: rejects except with `-D p=false` | the same (decisive: the `p` configuration fails on its own) |
| **branch-local memories**: each branch declares `m` and a `g` using `m.size()` | none; `-D p`; `-D p=false` | reference: `-f wat` accepts; `--desugar` refuses without `-D` | the same |
| **silent selection**: inconsistent then `h() -> &?any`, else `h() -> &?eq`, `fn f() { let y = h(); }` | none; `-D q` | reference: accepts, `(local $y eqref)` | Lean: accepts with the owner plan, `(local $y eqref)` (#8133 made it unsupported; before that, accepted with `anyref`) |
| **duplicates with one header**: `h() -> i32` under `a` and under `not(a)`, statement guards in `f` | none; `-D a`; `-D a=false` | accepts | accepts; `stitch.py`: resolved per assignment and normalized in order, equal to upstream's |

The last row is the remaining divergence, reported separately for each side:
- **Reference:** accepts in `-f wat`, and refuses in the other two modes.
- **Lean:** unsupported in `-f wat`, and refuses in the other two modes.

Every configuration type-checks, so the module is not rejected. The combined lowering,
which elaborates all branches over the union of their declarations, then fails.

That failure is reported conservatively, as "combined conditional lowering failed after
each configuration type-checked". It does not by itself prove that the failing location
is unreachable. Contradictory guards are only the observed cause, and the union context
could also lose a guard-dependent binding or type. The location is not tracked.

**Users of `-f wat`.** Nothing in CI runs `wax-full-lean`. The `wax-conformance`
workflow runs the reference with `--wat-arg=--desugar`. Every documented candidate
command for `wax-full-lean` passes `--wat-arg=--desugar`: the lowering doc, the
conformance doc, the expected-failure file header and the driver docstring.

**Statement-level `#[if]`** (#8075, on #8064's `Instr.ifAnnotation`),
differential-checked the same way. The fixtures are:
- a guarded call;
- nested guards with an `#[else]`, under no `-D` and under `-D a`, `-D b`, `-D a=false`,
  `-D b=false`, and `-D a -D b=false`;
- `#[if]`/`#[else]` that both `return`;
- one branch returning a float;
- a `let` in a branch;
- branches that each leave a value;
- the text lane's `tests/wax-full/text/stmt-if.wax`.

Every verdict agrees with upstream in all three modes. Every `-f wat` output equals
`wax -f wat --unfold`, ignoring comment lines.

**Stack and initialization across a statement guard**, differential-checked against
`wax` v0.3.0 in `-f wat`, `--desugar` and `-f wasm`:

| module | `wax` v0.3.0 | full compiler |
| --- | --- | --- |
| `x; #[if(a)] { _ + 1; }`: a live value consumed by the branch, passed through otherwise | `-f wat` accepts; the others refuse | `-f wat` byte-identical; the others refuse |
| `x; #[if(a)] { _ + 1; } #[else] { _ * 2; }`, and two live values with `_ + _` / `_ - _` | the same | the same, byte-identical |
| a non-null local assigned in both branches, read after | the same | the same, byte-identical |
| assigned only in the then-branch, read after | rejected in every mode: "The local variable 'r' has not been initialized." | the same rejection |
| assigned in the then-branch, `return` in the else-branch, read after | rejected (upstream reports it in the `not a` configuration) | rejected |
| nested: an inner `#[if(b)]`/`#[else]` both assigning, inside an open `#[if(a)]` whose else assigns | accepts, without `-D` and with each of `-D b`, `-D b=false`, `-D a`, `-D a=false` | accepts in all five; `-f wat` byte-identical; `-f wasm -D a=false` byte-identical |
| nested, inner then-branch only | rejected without `-D`, and with `-D b=false` or `-D a`; accepts with `-D b` or `-D a=false` | the same in all three modes; accepted outputs byte-identical |
| an assignment inside `do { }` within the outer then-branch | rejected (block-scoped initialization), except with `-D a=false` | the same; `-f wasm -D a=false` byte-identical |

The nested rows check that each join reads its own branch's end state (`State.seqUninit`
is written by the branch's own `seqWith` last), not a nested sequence's.

Before this change, the first three rows reported "combined conditional lowering failed",
because branches started from an empty stack and lost their initializations.

The end-to-end guarded-call follow-up to #8064 is #8080's `WAX_CANDIDATE_STRICT=all`
check (harness revision `bc15a2cd`, run with the driver built from `main` at `14823d57`)
of the text lane's `guarded-call.wax` and `nested-guard.wax` fixtures, in all
three modes. With #8075:
- the open guards are refused in plain WAT and binary, as the reference refuses them;
- every resolved configuration matches the reference in all three modes;
- one Wax-WAT layout difference remains, kept separate as the text lane's (#8071): a
  then-only module-level `(@if …)` (`then-only.wax`) is printed on one line, where
  upstream breaks it after the condition. Re-run with the stack and initialization
  change below, `nestNone` is now `same`.

With #8064's compact conditional layout, two module-level outputs that used to be
byte-identical now differ in layout only: a then-only `(@if …)` around one function
prints on one line, where upstream breaks it after `$cond`. The tokens are the same, and
this is reported to the text lane.

**Corpus re-run** on `main` at `6a418d92`, which includes #7999, with this change: 416
cases, `pass=1192 xfail=21 fail=0 xpass=0 unchecked=3 unsupported-cases=0`. The corpus
has no unresolved-conditional case, so the table above is this work's own differential
evidence.

**API impact.**
- **Unchanged:** `Pipeline.compile`, `compileWat` and `compileDecomp` keep their
  signatures. `compileWat .plain` now refuses an open conditional, and `.wax` prints it.
- **Lowering:** `Lower.lowerModule` accepts conditional fields. The loop is now
  `Lower.lowerFields` (`FieldCtx`/`FieldState`), and `synthesizedFields` gains a
  `declare` flag.
- **Driver:** `wax-full-lean -f wat` now prints Wax WAT, and `--desugar` selects plain
  WAT.
- **Statement-level `#[if]`** lowers to the target's instruction-level conditional,
  `Instr.ifAnnotation` (#8064, text-only: `Spelling.binary.Cond = Empty`). A `let`
  directly inside a surviving branch is rejected first, with upstream's message.
  Statement conditions join the enumerated configurations (`Pipeline.bodyConds`). For
  the combined lowering, the elaborator (`Elab.elabDescWith`) types each branch in turn.

  What each branch starts from, and what it shares with the other branches:

  | state | treatment |
  | --- | --- |
  | operand stack | isolated, from the same entry. `seqWith` hands the whole stack the statements before the guard left to the statement (`statementArgs`), and each branch starts from it, so a branch's `_` takes a live value, as upstream inlines the chosen branch. Without `#[else]` the stack passes through. Afterwards the stack is the branches' exit stacks, joined; differing heights are reported. |
  | reachability | isolated: reset to the entry's before each branch. Afterwards it is reachable when some branch falls through, or there is no `#[else]`. |
  | local scopes | isolated: each branch has its own (`seqWith` restores them). |
  | definite initialization | isolated, from the same entry. Afterwards a local is initialized when every branch that falls through initialized it; a missing `#[else]` initializes nothing. `seqWith` records each branch's final state in `State.seqUninit`. |
  | holes and block arguments | isolated: `seqWith` saves and restores them. |
  | labels | shared: branches to outer labels from either branch count. |
  | the inference store | shared: a type constraint from either branch holds afterwards. Each configuration is still typed on its own. |

**Compared with `wax` v0.3.0**, beyond the corpus:

| module | `wax` v0.3.0 | full compiler |
| --- | --- | --- |
| two-branch `fn size`, unresolved, `-f wat` | `(@if $debug (@then …) (@else …))` | the same text, byte for byte (`--unfold` layout) |
| the same, `-f wasm` | "Conditional annotations cannot be emitted…" | the same refusal |
| the same, `--desugar` | "A conditional annotation cannot be desugared…" | the same refusal |
| `-D debug` given | the then-branch, no `(@if)` | the same |
| a type error only under `debug` | rejected, "reachable when debug" | rejected (message differs) |
| `conditional/unbound-guarded` without `-D` | rejected, unbound `g`, "reachable when not debug" | rejected |
| `conditional/items-else` without `-D` | `(@if …)` with a global and functions per branch | the same tokens; long branches are laid out on one line (#7744's renderer) |
| `conditional/export-guard` without `-D` | `(@if (not $bootstrap) (@then (export …)))` | the same tokens; the short clause is broken over lines |
| `conditional/alias-narrow` without `-D` | an alias defined differently per branch | unsupported |

## Target gap analysis: Silmaril's Wasm stack

The table below covers `Silmaril.Wasm.Module` and its certified tools:

- `Binaryen.Exe.encodeModule?`, with soundness theorem `encodeModule?_sound`;
- `Binary.Core.Decode.decode?`;
- `Validation.Check.validate?`, sound and complete;
- `Tools.Print.printModule`, whose output is checked by read-back.

Legend: ✓ supported, ◐ partial, ✗ absent.

| Family | AST | Certified encoder | Decoder | Text | Validator | Evidence |
| --- | --- | --- | --- | --- | --- | --- |
| GC, typed refs, tail calls, `try_table` | ✓ | ✓ | ✓ | ✓ | ✓ | `Instructions.lean`; `Binaryen/Exe/Encode.lean` `0xFB` cases |
| Legacy `try`/`catch` | ◐ side AST | ✗ | ✓ | render only | ✗ | `Extensions/LegacyExceptions/Types.lean` |
| Block types with parameters (`typeIdx`) | ✓ | ✓ | ✓ | ◐ certified WAT syntax rejects them | ✓ | `Binaryen/Toolkit/WatSyntax.lean` `blockTypeSyntax?` |
| SIMD, relaxed SIMD | ✓ | ✓ | ✓ | ✓ | ✓ | `Ops.lean`, `SIMDEncode.lean`, `Validation/Instr/Vector.lean` |
| Stack switching | ✗ | ✗ | ✗ | ✗ | ✗ | `Types.lean`: `AbsHeapType` has no `cont`, `CompositeType` no `cont` |
| Wide arithmetic | ✗ | ✗ | ✗ | ✗ | ✗ | `Ops.lean`: no `add128`/`mul_wide` |
| Threads (shared memory, atomics) | ◐ side AST | ✗ | ✓ | render only | ✗ | `Extensions/AtomicMemory/Types.lean`, `Extensions/SharedMemory.lean`; `Encode.lean` doc: "Shared memories remain unsupported" |
| Custom descriptors, exact types | ✗ | ✗ | ✗ | ✗ | ✗ | `Types.lean`: `RefType` has no exact flag, `SubType` no descriptor clauses |
| Custom page sizes | ✗ | ✗ | ✗ | ✗ | ✗ | `Types.lean` `Limits`/`MemoryType` |
| Branch hints, compilation hints | ✗ not in `Module` | ◐ `Tools.Layout.branchHintSection` | skipped | ✓ printer | n/a | `Tools/Layout/Defs.lean` |
| Name section (extended subsections) | ✗ not in `Module` | ◐ `Tools.Names` builds it from a WAT tree | skipped | ✓ printer | n/a | `Tools/Names/Defs.lean` |

`Tools.WastEnc` covers every family above, but it is documented as unverified. It encodes from
S-expressions and never builds a `Module`.

So `Silmaril.Wasm.Module` can be the target only for modules in the Core 3.0 + SIMD subset,
without hints or names. Full Wax output therefore goes through the `Full.Compile.Target`
syntax. Agreement with the certified stack is proved on the common subset (track T7 below).

## Work breakdown

The tracks are separable. Each one owns its own modules.

| Track | Scope | Depends on | Upstream |
| --- | --- | --- | --- |
| T1 ✓ | Target syntax, opcode tables, instruction encoder (this change) | — | `ast.mli`, `atomics.ml`, `wasm_output.ml` `Encoder` |
| T2 ✓ | Target module shape (payload, metadata, encoding) and the module writer. Covers: sections 1–13; data count; imports (including compact groups and exact function imports, `0x20`); the `name` section with extended subsections; `metadata.code.{branch_hint,instr_freq,call_targets,compilation_priority}` sections. | T1 | `wasm_output.ml` `module_`, `hints.ml` |
| T3 | Text instance and resolver (`Spelling.text`): name resolution, implicit type uses, alias expansion, desugaring of `String`/`Char` | T1 | `text_to_binary.ml`, `resolve.ml`, `desugar.ml` |
| T4 | WAT printer for the text instance, flat and folded | T3 | `output.ml`, `folding.ml` |
| T5 ◐ | Target validator for modules beyond the Core subset: the extension families (stack switching, wide arithmetic, threads, descriptors, page sizes) and the ordinary instructions in the same bodies, with a module checker plugged into `emit`. Status and gap table: [Wax full target validation](wasm-wax-full-validate.md) | T1, T2 | `validation.ml` |
| T6 (started) | Elaboration (`Full/Elab`), split into lanes (see "Typing (T6)"). Done: the environment, the inference store, and the numeric and locals lanes. | grammar track's AST (#7688) | `typing.ml`, `typing_env.ml`, `simd.ml`, `infer.ml` |
| T7 | Bridge to `Silmaril.Wasm.Module` on the Core 3.0 + SIMD subset, and a theorem that the full encoder agrees with `Binaryen.Exe` there | T1, T2 | — |
| T8 (started) | Lowering from typed Wax to the text instance (`Full/Compile/Lower`). A module vertical slice (`Lower.Module`, `Lower.ModuleTests`) lowers whole modules: types, aliases, functions, globals, imports, memories, tags, exports and start. Done: types (`Lower.Types`), attributes (`Lower.Attributes`: exports, guarded exports, start, compilation priority, module name, features), names (`Lower.Namespace`), and the numeric and locals lanes with the function field (`Lower.Body`). Next: the remaining module fields and lanes. | text module shape (T2), T6 | `to_wasm.ml` |
| T9 | Differential harness over upstream's test corpus (reference binary and `wasm-tools`) | T2, T4, T8 | `test/` |

## Integration contract with the grammar track

`Full/Elab` consumes the grammar track's AST, a transcription of `src/lib-wax/ast.mli`.
`Full/Compile` produces `Target.Instr` and the module syntax of T2/T3. The modules here
depend on nothing from `Full/{Syntax,Lex,Parse}`.
