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
| module fields: data and element segments, tables, conditional fields, the declarative segment for `ref.func` | in progress | integrator | `module_` |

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
frontEnd (#7751, #7763) → Lower.lowerModule (#7730) → Resolve.module_ (#7744) → Binary.outputBytes
                                                     ↘ Wat.renderModule .plain (#7744)
```

- `Pipeline.compile` and `compileWat` take Wax source bytes.
- `compileDecomp` takes a decompiler's `Module DecompInfo`. It erases the width
  expectations (`Module.mapInfo DecompInfo.erase`, contract v2) before lowering.
- Errors are structured:
  - `parse`, `specialize` and `typing` are rejections;
  - `unsupported (owner)` is a construct a lane or module field does not implement yet;
  - `resolve` and `encode` are failures of the later stages.
- The driver prints `unsupported (OWNER): …` or `error: …`. Only the former matches
  the candidate's `--unsupported '^unsupported'`.

**Candidate run** (2026-12-05). The pipeline was built on the staging integration
`wax/full-staging`: main, with the gc wiring and type-section check (#7868), the module fields and `<string>` (#7894), trailing values in check position (#7910), and stack holes and block parameters (#7917). It was run against
the 410-case corpus (`docs/projects/wasm-wax-conformance.md`):

```sh
lake build wax-full-lean
python3 -I tests/wax-full/harness.py candidate --compiler .lake/build/bin/wax-full-lean --wat \
  --unsupported '^unsupported' --xfail tests/wax-full/xfail/wax-full-lean.txt
```

| | cases |
| --- | --- |
| tested (in profile) | 403 |
| agree with the reference on every check | 382 |
| expected failures, listed with reasons in `tests/wax-full/xfail/wax-full-lean.txt` | 21 |
| unsupported, never counted as passing | 7 |

The 21 expected failures are all `wat` checks of cases whose `family.toml` declares a
WAT limit: the reference's own WAT fails the same reassembly check. In 19 of them the
candidate's WAT equals `wax -f wat --unfold`, ignoring comment and blank lines. In the
other two (`lexical/comment-only`, `lexical/module-name-empty`) the tokens are the same,
and only the layout and a source comment differ.

The 3 unchecked results belong to a case where the reference crashed when it was
recorded.

The unsupported cases by owner:
- **`br_table`, `dispatch` and `match`, 5:** #7921.
- **Continuation ascriptions (handlers), 2.**

Unresolved conditionals (`#[if]` that `-D` leaves open) are not lowered yet. For binary
output the reference always rejects them (`Conditional_in_binary`, after typing every
configuration), so the pipeline gives that rejection. As WAT they are reported as
unsupported.

No case is accepted that the reference rejects, and no emitted binary fails validation.
The runs that exposed such cases led to:
- `Lower.Check`;
- the custom-descriptors gate;
- the type-section check (`Elab.GC.TypeTable.checkDefs`) after `..` splices are expanded;
- the reference's hash-table order for the declarative element segment;
- uninitialized non-null locals;
- `br_if` with values;
- typing a function's final divergent block.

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
| T5 | Target validator for the families Silmaril cannot validate: stack switching, wide arithmetic, threads, descriptors, page sizes | T1 | `validation.ml` |
| T6 (started) | Elaboration (`Full/Elab`), split into lanes (see "Typing (T6)"). Done: the environment, the inference store, and the numeric and locals lanes. | grammar track's AST (#7688) | `typing.ml`, `typing_env.ml`, `simd.ml`, `infer.ml` |
| T7 | Bridge to `Silmaril.Wasm.Module` on the Core 3.0 + SIMD subset, and a theorem that the full encoder agrees with `Binaryen.Exe` there | T1, T2 | — |
| T8 (started) | Lowering from typed Wax to the text instance (`Full/Compile/Lower`). A module vertical slice (`Lower.Module`, `Lower.ModuleTests`) lowers whole modules: types, aliases, functions, globals, imports, memories, tags, exports and start. Done: types (`Lower.Types`), attributes (`Lower.Attributes`: exports, guarded exports, start, compilation priority, module name, features), names (`Lower.Namespace`), and the numeric and locals lanes with the function field (`Lower.Body`). Next: the remaining module fields and lanes. | text module shape (T2), T6 | `to_wasm.ml` |
| T9 | Differential harness over upstream's test corpus (reference binary and `wasm-tools`) | T2, T4, T8 | `test/` |

## Integration contract with the grammar track

`Full/Elab` consumes the grammar track's AST, a transcription of `src/lib-wax/ast.mli`.
`Full/Compile` produces `Target.Instr` and the module syntax of T2/T3. The modules here
depend on nothing from `Full/{Syntax,Lex,Parse}`.
