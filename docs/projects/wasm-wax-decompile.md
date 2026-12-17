# Wax decompilation conformance: Wasm to Wax and back

This is the decompilation lane of the Wax conformance work. It covers WebAssembly binaries
decompiled to [Wax](https://tarides.com/blog/2026-11-26-wax/) and recompiled, in both directions,
for the pinned reference `wax` 0.3.0
([ocsigen/wax](https://github.com/ocsigen/wax) `a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`).

The compilation lane, Wax to Wasm, is described in
[Wax conformance](wasm-wax-conformance.md). This lane shares that lane's pins, tool checks and CI
job. Its files are in `tests/wax-full/decompile/`. It does not depend on any Lean implementation.
It defines the command line a Lean decompiler has to provide to be measured the same way
([Running a candidate](#running-a-candidate)).

The checks compare the reference against independent inputs and an independent validator. They
show agreement on the cases tested, not correctness in general.

## The two directions

- **Binary direction** (`decompile.py baseline`). An input module is decompiled to Wax
  (`wax IN.wasm -f wax`), the Wax is recompiled (`wax OUT.wax`), and the result is compared with the
  input. No input module is produced by Wax:
  - `.wat` inputs are assembled by the pinned `wasm-tools`.
  - `.wasm` inputs are written byte by byte by `binaries.py`, using neither Wax nor wasm-tools.
    `binaries.py --check` verifies that the committed bytes still match their definitions.
- **Source direction** (`decompile.py sources`). Each accepted case of the compilation corpus
  (`tests/wax-full/cases`) goes through three steps:
  1. compile it to W1;
  2. decompile W1 to Wax;
  3. recompile that Wax to W2.

  W2 is compared with W1, and decompiling W2 must give the same Wax text again. Exceptions are
  declared in `sources.toml`, one reason per group of cases. A declared exception that starts
  passing is an error.

## Checks

| check | what it compares |
|---|---|
| `roundtrip` | the module recompiled from the default decompilation, against the input, at a [level](#levels) |
| `faithful` | the same comparison for `--faithful` decompilation. Upstream says `--faithful` recompiles opcode for opcode, apart from local order, the name section and type numbering. |
| `names` | every name in the input's `name` section is kept at the same index |
| `custom` | every custom section other than `name` comes back with the same content |
| `fixpoint` | decompiling the recompiled module reproduces the same Wax text |
| `validate` | `wasm-tools validate` accepts the recompiled module |
| decompile outcome | the reference decompiles the input, or rejects it with the declared diagnostic. Each input is also marked `valid`, `invalid` or `malformed`, and wasm-tools must agree. |

Rules for `names`:
- Synthesized names may be added, such as `x` for an unnamed parameter.
- A name that cannot be written in Wax may be renamed, but only as a declared normalization with a
  reason.

## Levels

- **`bytes`:** the non-custom sections are byte-identical.
- **`normalized`:** the two modules are identical after one fixed normalization, N:
  1. drop all custom sections;
  2. print the module with the pinned wasm-tools;
  3. parse it back with the same wasm-tools.

  N removes differences that are purely about encoding:
  - over-long LEB128 in sizes, counts, indices and immediates;
  - empty sections;
  - a data count section that no instruction needs. The reference always emits one when the
    module has data segments.

  N does **not** merge split local runs, and does not rewrite block types given by type index.
  Those differences are reported, not hidden.
- **`differs: section ids …`:** the modules are not equal even after N. The ids say which
  sections still differ.

A case may expect `normalized` only when the note says which encoding difference it is. Anything
worse is declared as `limit: <reason>`.

## Corpus

- **Feature families** (`.wat`): Core 1.0/2.0 code, the name section, references and calls, GC,
  exceptions (including legacy), SIMD (including relaxed), the memory proposals (memory64,
  multi-memory, custom page sizes, threads, wide arithmetic) and stack switching.
- **`noncanonical`:** valid modules in non-minimal encodings that another producer may legally emit:
  - LEB128 sizes, counts and indices padded to 5 bytes;
  - signed immediates at their maximum length (5 bytes for s32, 10 for s64);
  - split local runs, including an empty run;
  - a block type given by index;
  - padded memory arguments with below-natural alignment;
  - present but empty sections.
- **`metadata`:**
  - unknown custom sections before, between and after the other sections;
  - `producers` and `target_features`;
  - a name section, also placed first;
  - `sourceMappingURL`.
- **`rejects`:** malformed bytes and well-formed but invalid modules:
  - a LEB128 one byte too long;
  - a section that runs past the end;
  - a wrong version;
  - function and code counts that differ;
  - a non-UTF-8 export name;
  - an unknown section id;
  - a type error;
  - a local index out of range.

  These are ordinary decoder and validator cases, not exploit fixtures.

<!-- BEGIN harness.py report -->

Binary direction:

| family | title | inputs | decompiled | bytes | normalized | differs (declared) |
|---|---|---|---|---|---|---|
| exceptions | Exception handling | 12 | 10 | 7 | 0 | 3 |
| gc | Garbage collection | 13 | 13 | 8 | 0 | 5 |
| memory-proposals | Memory proposals | 13 | 13 | 9 | 0 | 4 |
| metadata | Custom sections and names | 5 | 5 | 5 | 0 | 0 |
| mvp | Core 1.0 modules | 16 | 16 | 8 | 2 | 6 |
| names | Name section | 12 | 12 | 9 | 2 | 1 |
| noncanonical | Valid non-canonical encodings | 7 | 7 | 0 | 5 | 2 |
| refs-calls | References, tables and calls | 12 | 12 | 5 | 0 | 7 |
| rejects | Malformed and invalid binaries | 8 | 0 | 0 | 0 | 0 |
| simd | SIMD and relaxed SIMD | 12 | 12 | 9 | 0 | 3 |
| stack-switching | Stack switching | 8 | 8 | 7 | 0 | 1 |
| **total** | | **118** | **108** | **67** | **9** | **32** |

Declared limits (binary direction):

| case | check | reason |
|---|---|---|
| `exceptions/catch_all_ref.wat` | roundtrip | documented divergence 7: the exnref local and the landing-pad block result, only ever holding catch_all_ref's (ref exn), tighten to (ref exn) |
| `exceptions/structured_try.wat` | names | the recovered structured try renames the per-arm handler labels (on_overflow->catch, on_div_zero->catch_1) |
| `exceptions/tags_multi.wat` | roundtrip | export order is not preserved (undocumented): the tag export "chained", first in the input's export section, is recompiled after the function exports; and (divergence 7) the exnref local and landing-pad block result tighten to (ref exn) |
| `exceptions/tags_multi.wat` | faithful | export order is not preserved (undocumented): the tag export "chained" moves after the function exports |
| `exceptions/finally_pending.wat` | roundtrip | documented divergence 7: the landing-pad block declared (result exnref) tightens to (result (ref exn)), the type catch_all_ref delivers |
| `exceptions/finally_pending.wat` | faithful | divergence 7 is not gated by --faithful: the landing-pad block result tightens to (ref exn) |
| `exceptions/finally_pending.wat` | names | the block/try_table pair is recovered as a structured try, whose lowering renames the labels (done->join, pad->catch) |
| `gc/array_ops.wat` | roundtrip | local order is not preserved (documented divergence 1): sum_s declares $i before $s, the decompiler scopes $i inside the loop block and recompiles $s first, swapping local indices 1 and 2 |
| `gc/array_ops.wat` | faithful | local order is not preserved (documented divergence 1), as for roundtrip |
| `gc/array_ops.wat` | names | the local names follow their locals to the swapped indices (sum_s locals 1 and 2) |
| `gc/cast_ladder.wat` | names | match recovery replaces the ladder's label names with the lowering's own (escape->default, on_null->arm_3, on_pair->arm_2, on_box->arm_1, on_i31->arm) |
| `gc/cast_fail_chain.wat` | roundtrip | documented divergence 3, only partly: the last br_on_cast_fail block (whose arm drops the cast value) is recovered as a one-arm match and re-lowers to a br_on_cast ladder with an escape block; the two earlier blocks, whose arms consume the cast value inline, stay flat |
| `gc/cast_fail_chain.wat` | names | the recovered match renames the last block's label (not_node->default) |
| `gc/subtype_chain.wat` | roundtrip | documented divergence 7: struct.set $Any on a (ref $Rect) operand recompiles with the more precise immediate struct.set $Rect |
| `gc/subtype_chain.wat` | faithful | documented divergence 7 is not gated by --faithful: struct.set $Any becomes struct.set $Rect |
| `gc/vtables.wat` | roundtrip | the elem declare segment is dropped because the only ref.func uses are in global initializers, which do not need a declaration; undocumented in round_trip.md, recompiled module still validates |
| `gc/vtables.wat` | faithful | the elem declare segment is dropped, as for roundtrip |
| `gc/redundant_casts.wat` | roundtrip | documented divergence 4: the non-null upcast, identity and nullable upcast ref.casts are erased, and struct.get $base 0 on the uncast (ref $derived) operand tightens to struct.get $derived 0 (divergence 7) |
| `gc/redundant_casts.wat` | faithful | --faithful keeps the two non-null redundant casts but, as documented, still erases the nullable upcast ref.cast (ref null $base) |
| `memory-proposals/memory_import_export.wat` | roundtrip | the inline export of the defined memory, first in the input's export section, is emitted last (the reference orders exports by its Wax item order: the import, the function, then the defined memory) |
| `memory-proposals/memory_import_export.wat` | faithful | --faithful keeps the same export reordering |
| `memory-proposals/atomics_rmw.wat` | roundtrip | the memory export, first in the input's export section, is emitted after the function export (the reference orders exports by its Wax item order) |
| `memory-proposals/atomics_rmw.wat` | faithful | --faithful keeps the same export reordering |
| `memory-proposals/atomics_sync.wat` | roundtrip | the memory export, first in the input's export section, is emitted after the function exports (the reference orders exports by its Wax item order) |
| `memory-proposals/atomics_sync.wat` | faithful | --faithful keeps the same export reordering |
| `memory-proposals/atomics_sync.wat` | names | the reference names the unnamed memory `m` and renames the input's parameters `m` to `m_2`, so the recompiled name section loses the input's local names |
| `memory-proposals/wasm_init_memory.wat` | names | the data segment names `.tdata` and `.rodata` are not Wax identifiers, so the decompiler names them `d` and `d_2` and the recompiled name section carries those |
| `memory-proposals/table64.wat` | roundtrip | the flag-0 element segment `(i64.const 0) func 0 1` (funcref, index list) decompiles at the tightened type `&func` and recompiles as a flag-6 segment with an explicit table and `(ref func)` expressions |
| `memory-proposals/table64.wat` | faithful | --faithful re-encodes the element segment the same way (flag 6, `(ref func)` expressions) |
| `metadata/custom_interleaved.wasm` | custom | Wax has no syntax for an arbitrary custom section, so the decompiler drops unknown custom sections; they carry no semantics, but the information is lost |
| `metadata/producers_target_features.wasm` | custom | producers and target_features are dropped on decompilation (a source-level #![feature] regenerates target_features on compilation, but not from a decompiled binary) |
| `metadata/source_mapping_url.wasm` | custom | the sourceMappingURL section is dropped; the source map would not describe the Wax text anyway, so dropping it is justified |
| `mvp/locals_mixed.wat` | roundtrip | locals are renumbered: the reference declares each Wax local at its binding, so the recompiled local declarations come out in a different order (round_trip.md divergence 1); the opcode stream is otherwise identical |
| `mvp/locals_mixed.wat` | faithful | locals are renumbered: the reference declares each Wax local at its binding, so the recompiled local declarations come out in a different order (round_trip.md divergence 1); the opcode stream is otherwise identical |
| `mvp/select_return.wat` | roundtrip | the numeric typed select (select (result f64)) recompiles as an untyped select (round_trip.md divergence 5); the funcref typed select keeps its immediate |
| `mvp/select_return.wat` | faithful | --faithful does not gate divergence 5, so the numeric typed select loses its (result f64) immediate as well |
| `mvp/memory_ops.wat` | roundtrip | the export section order changes: the memory export, first in the input as an LLVM-style producer emits it, is attached to the memory item, which the reference prints after the functions, so it moves to the end of the export section |
| `mvp/memory_ops.wat` | faithful | same as roundtrip: --faithful also prints the memory item after the functions, so the memory export moves to the end of the export section |
| `mvp/imports_start.wat` | roundtrip | the export section order cannot be kept: Wax exports are attributes of the items, printed in index order (abort_alias on import 1, _initialize on func 2, write on func 3), while the input lists write, _initialize, abort_alias |
| `mvp/imports_start.wat` | faithful | same as roundtrip: the export order follows the item order in --faithful output too |
| `mvp/multivalue.wat` | roundtrip | locals are renumbered: the reference declares each Wax local at its binding (`let (q, r) = divmod(...)`), so the recompiled local declarations come out in a different order (round_trip.md divergence 1); the opcode stream is otherwise identical |
| `mvp/multivalue.wat` | faithful | same local renumbering as roundtrip |
| `mvp/multivalue.wat` | names | the local names q and r move with their locals, which the reference renumbers (q becomes local 3, r local 2), so they are not at their input indices |
| `mvp/deep_nesting.wat` | roundtrip | locals are renumbered: the reference declares each Wax local at its binding (acc at the function top, i inside the outer block), so the recompiled local declarations come out in a different order (round_trip.md divergence 1); the opcode stream is otherwise identical |
| `mvp/deep_nesting.wat` | faithful | same local renumbering as roundtrip |
| `mvp/deep_nesting.wat` | names | the local names i and acc move with their locals, which the reference renumbers, so they are not at their input indices |
| `names/hyphen_names.wat` | names | names with -, ., :: or * cannot be written as Wax identifiers; the reference replaces function, global and local names with generated ones (portable-int -> f, stack-pointer -> g, in-val -> x) without a naming warning, but sanitizes the label loop-exit to loop_exit, so all 7 names differ |
| `names/digit_names.wat` | names | names that start with a digit ($1x, $42, $0, $2nd) cannot be written as Wax identifiers; the reference replaces all four with generated names (f, f_2, x, x_2) rather than a sanitized form |
| `names/quoted_names.wat` | names | quoted names with a space or a double quote cannot be written as Wax identifiers and are replaced by generated names (quoted name -> f, with"quote -> f_2, locals -> x, x_2); the quoted name that is a valid identifier ($"plain") survives, and the export name "quoted name" is kept |
| `names/keyword_names.wat` | names | Wax reserved words (loop, fn, br, let, if, return, dispatch) cannot name Wax items or locals; the reference renames them with a _2 suffix (reserved-word-rename warning); the type name i32 and the label do are accepted as written and survive |
| `names/duplicate_names.wat` | names | Wax requires distinct names where the name section allows duplicates; the second function helper becomes helper_1 and the second local v becomes v_1, without a naming-conflict warning |
| `names/export_names.wat` | roundtrip | the export whose name equals the item's Wax name (f) is printed as a bare #[export] ahead of the item's other export attributes, so it moves from fifth to first among f's exports in the export section |
| `names/export_names.wat` | faithful | same as roundtrip: --faithful also hoists the bare #[export] ahead of the other export attributes |
| `names/generated_clash.wat` | names | real loss for the function d, renamed d_2 although data segments have their own namespace (language.md, Names and Scope) and Wax accepts fn d beside data d; the renames of the parameters x and m to x_2 and m_2 are justified, since they would shadow the global x and memory m that the bodies use |
| `noncanonical/split_local_runs.wasm` | roundtrip | the decompiler sinks local declarations to their first use, so the recompiled locals come in another order (i32 f64 f64 i32 for i32 i32 f64 f64); the input encoding itself (split runs, an empty run) is decoded correctly |
| `noncanonical/split_local_runs.wasm` | faithful | local order is not preserved by --faithful (upstream documents it) |
| `noncanonical/blocktype_index.wasm` | roundtrip | the block type given by index comes back in the value-type short form (block (result i32)); equivalent, but N keeps the indexed form, so the code sections differ |
| `noncanonical/blocktype_index.wasm` | faithful | as for roundtrip, --faithful also re-encodes the block type in short form |
| `refs-calls/call_indirect_c.wat` | roundtrip | the elem segment in the function-index encoding (elemkind func, flags 0) decompiles to a &func segment and re-encodes in the expression encoding with element type (ref func) and an explicit table 0; same elements, different encoding that N does not canonicalize |
| `refs-calls/call_indirect_c.wat` | faithful | same as roundtrip: --faithful re-encodes the function-index elem segment the same way |
| `refs-calls/ref_func_call_ref.wat` | roundtrip | call_ref of an immediate ref.func recompiles as call (round_trip.md divergence 6), the synthesized declarative segment lists negate before square (first ref.func use order), and the local declared (ref null $handler) tightens to (ref $handler) (divergence 7) |
| `refs-calls/ref_func_call_ref.wat` | faithful | --faithful keeps the nullable local but still fuses call_ref of ref.func into call and reorders the declarative segment |
| `refs-calls/tail_calls.wat` | roundtrip | return_call_ref of an immediate ref.func recompiles as return_call (divergence 6), so the declarative segment that only served that ref.func is dropped |
| `refs-calls/tail_calls.wat` | faithful | same as roundtrip: --faithful also fuses return_call_ref of ref.func and drops the declarative segment |
| `refs-calls/elem_modes.wat` | roundtrip | the declarative segment (elem 2) is dropped, because Wax has no declarative segments and ref.func $c is already declared by the passive segment, so the later segments and the table.init immediates shift down by one and the elem names declared/nulls/typed are no longer at their indices |
| `refs-calls/elem_modes.wat` | faithful | same as roundtrip: --faithful drops the declarative segment too |
| `refs-calls/elem_modes.wat` | names | the elem names after the dropped declarative segment move down one index (nulls 3 -> 2, typed 4 -> 3) and the name declared is lost |
| `refs-calls/elem_index_forms.wat` | roundtrip | each elem segment in the function-index encoding (flags 0, 1, 2) decompiles to a &func segment and re-encodes in the expression encoding with element type (ref func), the active one on table 0 with an explicit table index; same elements, different encoding that N does not canonicalize; the declarative segment (flags 3) is dropped because the passive segment already declares $b |
| `refs-calls/elem_index_forms.wat` | faithful | same as roundtrip under --faithful |
| `refs-calls/declare_used.wat` | roundtrip | a declarative segment named by elem.drop and table.init decompiles to an empty passive segment (elem decl: &func = []) and a fresh declarative segment is appended for ref.func $cb; both behave as a length-0 segment, so behaviour is unchanged, but the elem section differs |
| `refs-calls/declare_used.wat` | faithful | same as roundtrip under --faithful |
| `refs-calls/table_import_export.wat` | roundtrip | the active segment's explicit (table 0) (expression encoding, flags 6) re-encodes without the table index (flags 4), and the table export moves after the function export because exports follow the Wax item order (functions before tables) |
| `refs-calls/table_import_export.wat` | faithful | same as roundtrip under --faithful |
| `simd/shuffle_swizzle.wat` | names | the parameter name `table` is a Wax keyword, so the decompiler renames it `table_2` and the recompiled name section carries the new name |
| `simd/dot_kernel.wat` | roundtrip | the memory export is moved after the function export because the reference emits exports in its Wax item order (functions before memories), and the locals are renumbered by first assignment (end before acc) |
| `simd/dot_kernel.wat` | faithful | --faithful also moves the memory export after the function export and renumbers the locals (end before acc) |
| `simd/dot_kernel.wat` | names | the local renumbering swaps indices 3 and 4, so `acc` and `end` are named at each other's index |
| `simd/memcpy_kernel.wat` | roundtrip | the memory export, first in the input's export section, is emitted after the function export (the reference orders exports by its Wax item order, memories after functions) |
| `simd/memcpy_kernel.wat` | faithful | --faithful keeps the same export reordering (memory export after the function export) |
| `simd/simd_globals_data.wat` | roundtrip | the typed `select (result v128)` recompiles as an untyped `select` (round_trip.md divergence 5) |
| `simd/simd_globals_data.wat` | faithful | --faithful also drops the typed select's immediate (round_trip.md divergence 5) |
| `stack-switching/symmetric_switch.wat` | roundtrip | the elem declare segment is not preserved but regenerated from ref.func uses in code order (undocumented): the input's declare func $ping $pong recompiles as declare func $pong $ping |
| `stack-switching/symmetric_switch.wat` | faithful | the elem declare segment is regenerated in ref.func use order, as for roundtrip |

Source direction (230 accepted cases of tests/wax-full/cases):

| check | outcomes over the accepted source cases |
|---|---|
| roundtrip | bytes: 214, differs: 16 |
| faithful | bytes: 220, differs: 10 |
| names | lost 1 of 13: 1, lost 1 of 2: 1, lost 1 of 3: 2, lost 1 of 5: 1, lost 1 of 6: 1, lost 5 of 12: 1, lost 5 of 7: 1, lost 6 of 29: 1, ok: 221 |
| custom | ok: 230 |
| fixpoint | differs: 4, ok: 226 |

Declared limits (source direction, sources.toml):

| check | cases | reason |
|---|---|---|
| roundtrip | 7 | the decompiler attaches each export to its item and the recompiled export section lists them in item order, not source order; export order is visible (e.g. the order of a JS API exports object) |
| faithful | 7 | --faithful keeps instructions, not the export section order (see roundtrip) |
| roundtrip | 2 | the decompiler sinks each local's declaration to its first use, so the recompiled locals come in another order (upstream documents that local ordering is not preserved, even by --faithful) |
| faithful | 2 | local order is not preserved by --faithful (upstream: 'divergences from local ordering ... remain') |
| names | 2 | the local names follow the reordered locals, so the name at each local index changes |
| roundtrip | 2 | the decompiler infers a local's type from its initializer, so a local declared at an abstract supertype ((ref eq), (ref struct)) is recompiled at the narrower concrete type; --faithful keeps the declared type |
| roundtrip | 1 | the simplifier folds ref.func f; ref.cast; call_ref into call f (the normalization --faithful turns off) |
| roundtrip | 4 | a function whose type is structurally equal to a named function type used by a reference is decompiled without that type name, and recompiling adds a new function type; each further decompile/recompile cycle adds one more (7, 8, 9, 10 types over four cycles) |
| faithful | 1 | as for roundtrip: an added function type, and a (ref func) local recompiled as (ref $t) |
| fixpoint | 4 | each cycle adds a function type (see roundtrip), so the Wax text never reaches a fixpoint |
| names | 5 | names the compiler synthesizes that are not Wax identifiers ($<func:add>, $<string>) are renamed (t) on decompilation; a justified normalization since such a name cannot be written in Wax |
| names | 1 | an empty module name is dropped by the decompiler (#![module = ""] is not printed) |
| names | 1 | the decompiler recovers the labelled loop as an unlabelled while with a continue-expression; recompiling names the loop label 'loop' instead of the original 'l' |

<!-- END harness.py report -->

## Findings about the reference

The tables above list each finding with its case. Of the 108 accepted inputs, the default
round trip gives:

| outcome | inputs |
|---|---|
| byte-identical | 67 |
| identical after N | 9 |
| a declared difference | 32 |

Every accepted input reaches a fixpoint, and every recompiled module validates. Taken together:

- **Encoding is canonicalised.**
  - Padded LEB128, empty sections and padded memory arguments come back at `normalized`.
  - Split local runs, including an empty run, decode correctly but come back reordered (see local
    order below).
  - An indexed block type comes back in the short form.
  - Element segments in the function-index form (the usual clang shape) come back in the expression
    form, with element type `(ref func)` and an explicit table index. `--faithful` does this too.
- **Local order is not preserved, even by `--faithful`.** The decompiler moves each local's
  declaration to its first use, and each name moves with its local. Upstream documents this.
- **Export order follows item order.** Exports are written after their items, in item order, so the
  memory export that LLVM puts first moves to the end. Export order is visible, for example in a
  JavaScript exports object. This is the most common difference in the corpus.
- **Typed selects lose their type annotation.** `select (result t)` of a number or vector type
  comes back as an untyped `select`.
- **The default mode simplifies code.**
  - `ref.func f; call_ref` becomes `call f`, and `return_call_ref` of a `ref.func` becomes
    `return_call`.
  - Redundant casts are erased.
  - Types are tightened: locals, exnref blocks and `struct.get` / `struct.set` type immediates.

  `--faithful` turns off most of this. It still erases nullable upcasts and still tightens some
  immediates, as upstream documents.
- **Declarative element segments are rebuilt.** The decompiler regenerates them from the `ref.func`
  uses in function bodies:
  - a segment needed only by global initialisers is dropped;
  - a segment nothing needs is dropped, so later segment indices shift;
  - the order of the functions follows their first use.
- **Repeated cycles keep adding a function type** (source direction). When a function's type is
  structurally equal to a named function type used by a reference, the decompiler drops the type
  name. Each decompile/recompile cycle then adds one more function type, so these modules never
  reach a fixpoint.
- **Names are kept where Wax can express them**, across every index space: module, functions,
  locals, labels, types, tables, memories, globals, data, element segments, fields and tags. This
  includes non-ASCII identifiers. Some renames are justified, because the name cannot be written in
  Wax:
  - keywords get a `_2` suffix;
  - names that are not identifiers get generated names;
  - duplicates get a `_1` suffix.

  Some renames are real losses:
  - a function is renamed because a data segment shares its name, although the two are in
    separate namespaces;
  - labels are replaced when a `match` or structured `try` is recovered;
  - names move when local order or segment indices change.
- **Custom sections other than `name` and the hint sections are dropped.** This includes unknown
  sections, `producers`, `target_features` and `sourceMappingURL`. Wax has no syntax for them.
- **Inputs that are not valid are rejected:**
  - malformed inputs get decoder diagnostics;
  - invalid ones get type errors, although the CLI documentation says binary input is trusted and
    not validated;
  - `rethrow` is rejected as an unknown opcode;
  - `delegate` is rejected by name.

## Running

```sh
tools/wasm-tools/tests/fetch-pins.sh wasm-tools
python3 -I tests/wax-full/harness.py fetch
python3 -I tests/wax-full/decompile/binaries.py --check
python3 -I tests/wax-full/decompile/decompile.py lint
python3 -I tests/wax-full/decompile/decompile.py selftest
python3 -I tests/wax-full/decompile/decompile.py baseline     # binary direction
python3 -I tests/wax-full/decompile/decompile.py sources      # source direction
python3 -I tests/wax-full/decompile/decompile.py report --check
```

To change the records, run `baseline --update [--family F]` or `sources --update`. The expectations
in `family.toml` and `sources.toml` are still enforced during an update.

### Running a candidate

A candidate must provide the reference's command line:

- `EXE IN.wasm -i wasm -f wax -o OUT.wax [--faithful] [-X …]` decompiles;
- `EXE IN.wax -o OUT.wasm [-X …]` compiles.

The command is:

```sh
python3 -I tests/wax-full/decompile/decompile.py candidate --compiler EXE [--xfail FILE] [--family F …]
```

For each binary input it runs these checks:

| check | passes when |
|---|---|
| `decompile` | the candidate decompiles the input exactly when the reference does |
| `self` | the candidate compiles its own Wax output, at a level at least as good as the reference's `roundtrip` |
| `cross_ref` | the reference compiles the candidate's Wax, at least as well: the candidate's output is ordinary Wax |
| `cross_cand` | the candidate compiles the reference's Wax, at least as well: the candidate reads what upstream writes |
| `names` | the candidate keeps every input name, wherever the reference does |
| `validate` | wasm-tools validates the candidate's recompiled module, wherever it validates the reference's |

Levels are always measured against the input, never against the reference's output. So a
candidate that preserves local order passes wherever the reference does.

The expected-failure file follows the compilation lane's rules:
- one `family/file CHECK reason` line per expected failure;
- a listed check that passes (XPASS) is an error;
- an entry that matches no case is an error.

CI runs the reference as its own candidate.

## Limits of this evidence

- **No execution:** modules are not run, so behaviour is not compared. `bytes` and `normalized` are
  syntactic equalities, which imply the same behaviour. A `differs` result is not evidence of
  different behaviour.
- **Reference-specific records:** the Wax text the reference prints is recorded only by hash. It
  pins the reference's output and is not a requirement on a candidate.
- **Tool dependence:** N depends on the pinned wasm-tools printer and parser. A change to the
  wasm-tools pin can move cases between `normalized` and `differs`, and the baseline will report it.

## Lean implementation

This project formalizes a decompiler from WebAssembly to
[Wax](https://tarides.com/blog/2026-11-26-wax/) as executable Lean. It accepts a module as
abstract syntax (`Silmaril.Wasm.Module`) or as bytes, and produces a Wax AST and Wax text
that the full Wax parser reads back. The reference is
[ocsigen/wax `v0.3.0`](https://github.com/ocsigen/wax/tree/v0.3.0), commit
`a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`. Upstream's decompiler is
`src/lib-conversion/from_wasm.ml`, with `sink_let.ml` and `recover_match.ml`, and its printer
is `src/lib-wax/output.ml`. Its own account of round trips is
`docs/src/correspondence/round_trip.md`.

The named Wax fragment (`Silmaril.Wasm.Wax.*`, see [Wax](wasm/wasm-wax.md)) is a separate development.
The full-language modules are split between owners:

- Other lanes own `Silmaril.Wasm.Wax.Full.{Syntax,Lex,Parse,Elab,Compile,Theory}`.
- This project owns `Silmaril.Wasm.Wax.Full.{Decompile,Render}` and the decompiler-specific proofs.

## Status

| Stage | Module | State |
| --- | --- | --- |
| Input: certified decoding and validation | `Silmaril.Wasm.Wax.Full.Decompile.Input` | #7689 |
| Stack-to-tree recovery (Wasm side, lossless) | `Silmaril.Wasm.Wax.Full.Decompile.{Fold,Stack}` | #7694 |
| Conversion to the full Wax AST, slice 1 | `Silmaril.Wasm.Wax.Full.Decompile.Convert` | this change |
| Rendering, slice 1 | `Silmaril.Wasm.Wax.Full.Render` | this change |
| Driver | `tools/wax-decompile` (`wax-decompile`) | this change |
| Name section reader | `Silmaril.Wasm.Binary.Names` (#7707, split off) | merged |
| Target normalization `N`, round-trip theorems | `Silmaril.Wasm.Wax.Full.Decompile.RoundTrip` | waits for the full lowerer and parser |

## Slice 1: domain and exactness

`Convert.decompile` and `Convert.decompileBytes` cover the following:

- final function types, one per recursion group;
- imports and exports of functions and globals;
- defined plain memories (`i32` or `i64` addresses, with or without a maximum) and their
  exports; see [Defined plain memories](#defined-plain-memories);
- globals, functions and the start function;
- scalar numeric instructions;
- locals and globals;
- `drop`, `nop`, `unreachable` and untyped `select`;
- `block`, `loop` and `if`, including parameters and several results;
- branches and `return` with any number of values;
- `call`.

Anything else is `outOfDomain` with a reason. The conversion aims at
`lower (decompile m) = m` on its domain, never "an equivalent module":

- **No reliance on fusion.** A literal or conversion never sits directly under `-`, `as` or
  a method; it becomes its own statement, which the operator reads as `_`. This keeps
  `f32.const; f32.neg` and `i32.wrap_i64; i64.extend_i32_s` as two instructions, where
  upstream's own decompiler loses them (`round_trip.md`, divergence 6).
- **The one fusing spelling.** `i64.extend32_s` has no other spelling, so it is written
  `x as i32 as i64_s`.
- **Literals** are ascribed whenever their type is not the default, and floats are written
  in exact hexadecimal, with `nan:0x…` payloads.
- **Block type indices** are kept when they are the type a compiler looks up: the first
  equal final function type, and not writable in a short form. Any other block type index
  is out of domain.
- **Locals** are declared up front, in index order.
- **Field order** is types, imports, memories, globals, functions. Exports must appear in that
  order, otherwise the module is out of domain.
- **Out of domain:** typed `select`, which only an alias ascription can reproduce.

### Defined plain memories

`Convert.memField` writes the `i`-th defined memory as `memory m_i: at [min];` or
`memory m_i: at [min, max];`, with its exports as `#[export = …]` attributes, and
`Convert.decompile` places memories after imports and before globals. The renderer always prints
the limits, because `memory m: i32;` would mean a minimum of one page. The Core memory type has
only an address width and limits, so there is no shared flag or custom page size to drop.

- **Size guards.** Input validation rejects limits above `2^16` pages for `i32` or `2^48` pages
  for `i64`, or `min > max`, before conversion. Wax lowering rejects the same text with the same
  bounds, so every memory the decompiler accepts lowers.
- **Memory imports.** A single unexported plain memory import can replace the defined memories.
  It keeps its position among imports, external names, address type and limits and is named
  `m_0`. `Convert.importField_memory` proves the local conversion preserves the function and
  global counters. `RoundTrip/MemoryTests` checks full Core equality by evaluation on examples,
  not a general compile-back theorem. Multiple memory imports, mixed imported/defined memories
  and memory re-exports are rejected.
- **Instructions.** Size, grow, fill, copy, full-width scalar and packed integer accesses are
  supported. Data segments, tables, element segments and tags remain out of domain.
- **Export order.** Recompilation lists exports field by field: exports of imported functions
  and globals first, then memory exports, then exports of *defined* globals and functions. A
  module is accepted only when its export section already has that order. Several exports of one
  memory keep their input order. The usual LLVM order (the memory export first, with no imported
  field exported) is accepted. The order is not preserved in general:
  `ExportNormalize` can move exports into field order explicitly.
- **Memory-free modules** decompile exactly as before (the memory list is empty).

Evidence is in `RoundTrip/MemoryTests.lean`.
- Production `RoundTrip.pipeline` maps each sample back to a module equal to it in every field
  (`Bridge.moduleEq`, which `moduleEq_iff` proves equivalent to `=`).
- Exact rendered text is checked for a memory-plus-function module and for a two-memory module.
- The largest valid limits are `i32 [65536, 65536]` and `i64 [0, 2^48]`; one page above them is
  rejected.
- `[run, mem]` is rejected, and its normal form is `[mem, run]`.
- A module with an imported function and a memory exports, in order, the import, the memory
  twice (both name orders) and a defined function, and round-trips. A memory export before the
  import export is rejected.
- A sole memory import before or after a function import round-trips, including `memory.size`
  on memory32 and an i32 load/store on memory64. Invalid indices and address widths fail validation.

These are evaluated checks (`#guard`); the export-order rejection and the normal form are also
kernel-checked. The parametric results below concern defined memories, not imports.

**Parametric source side (`Param/MemPlain`).** For a plain memory field, these are proved for
every name `x` with `IdentOk x ':'`, either address type and all `u64` limits:
- production `Render.field` prints the line `memory x: at [lo(, hi)];` (`render_mem`);
- the line is a context-free lexer segment (`textSeg_mem`);
- production `moduleField` reads it back at any fuel `≥ 2` (`fieldCursor_mem`, an internal cursor
  lemma about `moduleField`'s own fuel argument);
- the parser's `u64OfIntLiteral?` reads every decimal `u64` back exactly
  (`u64OfIntLiteral_toString`).

`parseString_render_mem` composes these for the one-field module: production `Render.render`,
then `parseString`, gives it back up to locations. `memField_memPlainMod` ties it to production
`Convert.memField` on `memPlainMod mt` (one defined memory, nothing else), and
`parseString_render_memPlain` states the result for every Core memory type. `parseString` supplies
its own fuel, so these module results have no caller fuel premise. The tests compare production
`Convert.decompile (memPlainMod mt)` with `[memPlainTarget mt]` by derived structural `BEq` on
samples; that is evaluated, not proved.

**Parametric compile side (`Param/MemPlainLower`).** Production `Lower.lowerModule`,
`Resolve.module_ {}` and `Bridge.toCoreModule` (`RoundTrip.compileCore`) are proved on the located
one-memory module `memAstAt x a lo hi l0 l1`, for every name, address type, `u64` limits and
location (`lowerModule_memAstAt`, `compileCore_memAstAt`). The premise is production's own limits
check `Check.checkMemory`, which `checkMemory_of_valid` discharges from Core's
`MemoryType.Valid`. `memAstAt_of_reloc` shows every module equal to the field up to locations has
this form, so `compileCore_memPlain` holds for every parse result: under `mt.Valid`, it compiles
to `memPlainMod mt`. `render_parse_compile_memPlain` composes render, `parseString` and
`compileCore`. There is no fuel premise, and no instruction dispatcher is involved. The tests
evaluate that production rejects invalid limits; that converse is not proved.

**Round trip (`Param/MemPlainRoundTrip`).** Under `mt.Valid`:
- production `Validation.validate?` accepts `memPlainMod mt` (`validate_memPlain`);
- production `Convert.decompile` returns exactly `[memPlainTarget mt]` (`decompile_memPlain`);
- production `RoundTrip.pipeline` returns `memPlainMod mt` (`pipeline_memPlain`), so every
  decoder-accepted encoding closes (`bytesClosed_memPlain`).

There is no fuel premise. The tests evaluate that decompile rejects invalid limits; that converse is
not proved.

**Bytes (`Param/MemPlainBytes`, `Param/MemPlainBytesRoundTrip`).** Under `mt.Valid`, three
separate claims, each named by its kind:
- **encoder success, exact bytes:** production `encodeModule?` writes exactly
  `header ++ memSec mt` (`encodeModule_memPlain`);
- **a decoder-accepted witness:** production `decodeModule` reads those bytes as `memPlainMod mt`
  (`decode_memPlain`);
- **same-witness agreement:** the encoder's own output is that witness (`encode_decode_memPlain`).

Composed with `bytesClosed_memPlain` through `bytesClosed_encoded`:
- every accepted encoding goes through production decompile, render, parse and compile back to
  `memPlainMod mt` and re-encodes to `header ++ memSec mt`, its canonical form
  (`bytesClosed_encoded_memPlain`);
- on the encoder's own bytes, the whole cycle returns exactly those bytes
  (`bytes_roundTrip_memPlain`).

No fuel premise. The converse (rejection of invalid memories) is not claimed.

**Exported memory, source side (`Param/MemExp`).** `memExpMod mt name` is one defined memory
exported once as `name` (memory index `0`). Production `Convert.memField` writes it as
`memExpModTarget mt name`: the `MemPlain` field with the attribute `#[export = "name"]`, carrying
`name` verbatim (`memField_memExpMod`). The field has the `FieldRT` contract (`fieldRT_memExp`),
and production render then `parseString` give it back up to locations
(`parseString_render_memExpMod`). This holds for every Core memory type and **every** export name:
the string literal escapes what it must, so there is no name premise. No fuel premise. Validation,
lowering, the pipeline fixed point and bytes for this family, several exports of one memory,
imported memories, memory instructions and data segments are not covered yet.

### Evidence

- `Decompile.Convert.Tests` holds goldens of the rendered Wax and the out-of-domain and
  invalid cases.
- `tests/wax-full/decompile/roundtrip.py` round-trips every `tests/wax-full/decompile/valid/*.wat`:
  1. it assembles the fixture with the reference compiler (`wax` 0.3.0 release binary);
  2. it decompiles the binary with `wax-decompile`;
  3. it compiles the Wax back with the reference compiler;
  4. it checks that both binaries decode to the same `Wasm.Module` (`wax-decompile --same`).

  The comparison is on decoded modules. The reference compiler's `name` section, LEB128
  widths and framing are not compared.

```sh
lake build wax-decompile Silmaril.Wasm.Wax.Full.Decompile.Convert.Tests
python3 -I tests/wax-full/decompile/roundtrip.py path/to/wax-linux-x86_64 .lake/build/bin/wax-decompile
```

This is evidence, not a proof. The Lean-checked round trip through the repository's own
lowerer and parser is the `RoundTrip` stage.

## First checked parser/lowerer profile

`Silmaril.Wasm.Wax.Full.Decompile.RoundTrip` names the smallest inhabited singleton profile for
the next proof. `SingleI32Const` contains one module with one final function type, one exported
function, no imports or other sections, and a body consisting of one `i32.const`. The profile is
structural, so membership does not depend on pipeline success. This draft does not claim that the
production pipeline evaluates to the singleton.

`sourcePrefix_of_stages` proves the lawful Convert → Render → Parse composition under explicit
success hypotheses. The executable prefix guards run the actual production Convert and Render
results, compare the rendered text, parse that actual text, and inspect the parsed structure. The
complete `pipelineExact` guard then checks the resulting Core module's types, sections, function
body, and export against the singleton profile. These are executable checks, not kernel proofs.

The first kernel-evaluation blocker is `Convert.decompile singleI32Const` itself. Its validation
and stack-fold production path does not reduce definitionally. A kernel `decide` theorem for
fixed rendered parser acceptance also fails to reduce at the parser/lexer implementation
boundary. The draft therefore records executable evidence at the Convert/Render/Parse boundary
and makes no kernel parser-acceptance claim. Lowering remains a separate opaque boundary. This is
source-input work and does not state a byte-input theorem.

The concrete round trip is currently blocked by the production lowering phase. `Lower.lowerModule`
depends on `partial def lowerFields` and related partial traversals, so kernel evaluation cannot
reduce `pipeline singleI32Const`. The smallest missing production theorem is a lowering readback
lemma for the parsed rendering of `singleI32Const`, yielding the original Core module. A general
version is the decompiler-specific `LoweringSound` fact. The existing fragment-lane `ParserSound`
and `LoweringSound` statements do not provide it for `Convert.decompile`.

The first proof-only prefix slice records public validation and stack boundaries for this
singleton. `singleI32Const_valid` proves `Validation.ModuleValid`; `singleI32Const_input_ok`
packages it through `Input.ofModule`; `singleI32Const_context_isSome` checks the production
`Stack.moduleContext?`; and `singleI32Const_fold_isSome` obtains production
`Stack.foldModule?` success from the public stack totality theorem. These statements stop before
parser-facing recognizers and lowering. Concrete `Stack.step` and `foldFunc?` equations remain the
next small proof if reduction stays tractable. Parser discharge is coordinated with task 30dccb84,
and lowering remains with #8417.

The next proof-only probe checks the actual singleton `Stack.step` arity after obtaining the
production `moduleContext?` and `funcState?`. It records the computed `i32.const 7` arity as an
executable kernel-checked Bool equation and reuses `foldModule_of_valid` for the exactness
boundary. The probe extracts the instruction from the production function body. Its arity and
flatten proposition do not pin the concrete fold tree or the post-step state. It does not assert a
guessed context payload or expose module-file definitions.

The next fold-only slice gives the smallest concrete tree equation consumed by conversion.
`foldModule?` reduces to the singleton forest containing one `Fold.Term.node` for `i32.const 7`
with zero holes, no arguments, and no structured bodies. The equation uses the production
`foldModule?` definition and the actual fixture function. It leaves parser recognizers with task
30dccb84 and lowering with #8417.

The following conversion-prefix slice reuses that exact folded forest and evaluates the production
`Convert.forest` entry point with `singleI32Const.typeDefinitions` and depth `1`. Its kernel theorem
states that the actual singleton forest converts to the exact instruction produced by the production
`Convert.intLit .i32 (BitVec.ofNat 32 7)` helper, with no preceding statements or label uses.
These are exactly the typeDefinitions and depth passed by production `Convert.funcField`.
This is a conversion-prefix equation only. It does not evaluate the full `Convert.decompile`
validation and module assembly path, and it makes no parser, byte, lowering or general round-trip
claim. The regression target is
`+Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.ConvertTests`.

The next module-conversion milestone keeps the validation boundary explicit. Its current narrow
slice proves the production `funcField` result for the actual singleton function, using explicit
reduction equations for the fixture projection, type lookup, signature construction, and forest
assembly. Full `Convert.decompile` module assembly remains deferred until those production helper
equations are separately available. The proof does not copy conversion definitions or change
parser, byte, or lowering code. Its regression target is
`+Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.ModuleTests`.

The follow-up assembly draft adds concrete equations for the production `typeField` and
`loweredExports` calls. It then rewrites the existing fold, function-type, and function-field
results, with concrete projection equations of the fixture, into `Convert.decompile`. The
conditional helper `singleI32Const_decompile_of_input` takes the input witness.
`singleI32Const_decompile` is the direct equation
`Convert.decompile singleI32Const = .ok singleI32Const_decompiled`, which discharges the witness
internally. The expected AST stays the concrete singleton fixture. This remains source-side
conversion evidence and does not claim bytes, parser acceptance,
lowering, or a general round trip.

### Parametric literal readback (every integer constant)

`Silmaril.Wasm.Wax.Full.Decompile.Literal` proves the literal facts of the compile direction for
every value, not one fixture. At `i32`, the decompiler writes the decimal `n`, or `-n` for a
negative signed value (`intLit_i32`, the defining equation of `Convert.intLit`; stated for `i32`
only). The remaining lemmas are generic in the width `N`. `intSpelling b` is the decimal signed
value of `b : BitVec N`, which is the constant text the lowering's `-literal` fold produces when
its guard succeeds.

| Theorem | Production reader | Statement |
| --- | --- | --- |
| `negFits_neg` | `Lower.negFits`, through `Elab.Literal.int64?` | the folding guard succeeds on the magnitude of every negative `b`, `0 < N ≤ 64` (the fold branch itself is not stated) |
| `int64_repr` | `Elab.Literal.int64?` | reads `toString n` as `n`, for `n < 2^64` |
| `in_intSpelling` | `Text.IN` | the text-format relation holds between `intSpelling b` and `b` |
| `intLit_intSpelling` | `Tools.Wast.intLit?` | reads `intSpelling b` as `b` |
| `intBits_intSpelling` | `Resolve.intBits` | returns `b.toNat`, the bits the bridge turns back into `i32.const b` |

These lemmas do not prove that the parametric module `i32.const b` round-trips. The remaining gap
on that path, for an arbitrary `b`:

1. **Decompile.** Now proved: `decompile_constI32` (`Parametric decompile equation` below).
2. **Parse.** Now proved: `parseString_constText` (`Parametric parse equation` below), with the
   lexer lane's `LexInt.lex_constText`.
3. **Lower.** This is a future composition. The guard proved by `negFits_neg` is consumed in the
   `.unOp` case of `Lower.lowerDescWith` (`if fits then return [const ty ("-" ++ n)]`). Two things
   are missing. The first is an equation lemma for that case, with the operand typed `i32`. The
   second is a path through `Lower.lowerModule`, whose `lowerFields` and related traversals are
   `partial`, so this needs the lowering lane (#8417). Given both, the resolver lemmas above
   discharge the literal's bits.

### Parametric decompile equation

`Silmaril.Wasm.Wax.Full.Decompile.Param` defines `constI32 b`, the exported `() → i32` module whose
body is `i32.const b`, for every `b : BitVec 32`. `decompile_constI32` proves
`Convert.decompile (constI32 b) = .ok (constAst b)` for all `b`. The proof is kernel evaluation
with every definition unfolded. It runs through the production validation, expression recovery,
export-order check and module assembly, and none of these depends on the value of `b`. The
literal appears only as `Convert.intLit .i32 b`. The generated names are stated as
`Convert.typeName 0` and `Convert.funcName 0`; `typeName_zero` and `funcName_zero` give their
values.

### Parametric render equation

`Silmaril.Wasm.Wax.Full.Decompile.Param.Render` proves `render_constAst`: for every
`b : BitVec 32`, the production `Render.render` returns `constText b` on `constAst b`. That text is
`type t_0 = fn() -> i32;`, then `#[export = "run"]`, then `fn f_0: t_0() -> i32 {` with the body
`<litText b>;` and a closing `}`. `litText` is an alias of `Literal.intSpelling`, whose readback
`Decompile.Literal` proves. `decompile_render_constI32` composes the render equation with the
decompile equation. The proof unfolds the renderer by kernel evaluation, splits on the sign of `b`,
and normalizes through character lists. Its one digit lemma is that `toString n` never starts
with `-`, `+` or `!`. Parsing the text back is proved next (`Parametric parse equation`, with the
lexer lane's `LexInt.lex_constText`); lowering (#8417) is the remaining stage.

### Parametric parse equation

`Silmaril.Wasm.Wax.Full.Decompile.Param.Parse` proves `parseTokens_constToks`. For every
`b : BitVec 32`, the production `parseTokens` reads the shared token stream
`LexInt.constToks (decide (b.toInt < 0)) (toString b.toInt.natAbs)` back as `constAst b`, up to
locations. `Decompile.Param.ParseString` composes it with the lexer lane's
`LexInt.lex_constText`, which shows that the production `lex` of `constText b` is exactly that
stream:

- `parseString_constText`: `parseString (constText b)` equals `constAst b` up to locations;
- `parseString_constText_sameUpToLoc`: the same, stated with `SameUpToLoc`;
- `sourcePrefix_constI32`: the production prefix `RoundTrip.sourcePrefix` (`Convert.decompile`,
  `Render.render`, `parseString`) of `constI32 b` returns `constAst b` up to locations.

Lowering of the parsed AST back to the Core module is the remaining stage (#8417).

### Conditional compile equation

`Silmaril.Wasm.Wax.Full.Decompile.Param.Compile` defines the shared lowered template
`constLowered s`. The lowering lane checked it against the production output and owns no
competing definition (#8417). The module then proves:

- `resolveToCore_constLowered`: on success of the literal reader, `Resolve.module_` followed by
  `Bridge` of `constLowered s` is the Core module with the literal's bits;
- `pipeline_constI32`: `RoundTrip.pipeline (constI32 b) = .ok (constI32 b)` for every
  `b : BitVec 32`, from **two lowering premises** that stay explicit hypotheses until the
  lowering lane can discharge them:
  - `hlow`: lowering `constAst b` gives `constLowered (Literal.intSpelling b)`;
  - `htrans`: successful lowering transports to the reparsed module (failures not compared);
- `pipeline_constI32_of_sameUpToLoc`: the same from the lowering lane's single success-only
  premise on the profile.

`Param.Compile.Tests` holds executable regression tests. They run the production pipeline on
representative literals and compare encoded bytes. They are not a formal check of the premises.

### Exported numeric constants of every scalar type

`Silmaril.Wasm.Wax.Full.Decompile.Param.Num` extends the profile from `i32` to every scalar
type. `constI64 b`, `constF32 b` and `constF64 b` are the exported `() → t` modules whose body is
the constant with bits `b`. For floats this includes every NaN payload, infinities and signed
zeros. `constI32` is the `i32` member (`constI32_eq`). For every bit pattern, the production
`Convert.decompile` returns `constModuleAst` over the production literal helper, and the
production `Render.render` returns `constModuleText`:

- `(n : i64)` or `(-n : i64)`;
- `(<signed magnitude> : f32)`;
- `<signed magnitude>` for `f64`.

Parsing these texts back needs lexer lemmas for their templates, in the lexer lane. Lowering and
the byte entry are not covered here. `Param.Num.Tests` pins the rendered text at representative
bit patterns (executable only).

### Two exported constant functions

`Silmaril.Wasm.Wax.Full.Decompile.Param.Two` is the first multi-function profile. `twoConstI32 b₁ b₂`
has one type `t_0 = [] → [i32]`, two functions of that type with bodies `i32.const b₁` and
`i32.const b₂`, and the exports `"a"` and `"b"` in function order. For every `b₁ b₂`,
`decompile_twoConstI32` gives the production `Convert.decompile` result. It lists the type field,
then `f_0` exported `"a"`, then `f_1` exported `"b"`. `render_twoConstI32` gives the production
render, `twoConstText`. Names are the generated ones, and the name section is not read. A
variable number of functions, parsing the text back, lowering and bytes are not covered.

### Any number of exported constant functions

`Silmaril.Wasm.Wax.Full.Decompile.Param.Many` generalizes the two-function profile.
`manyConstI32 fs` has one type `t_0 = [] → [i32]` and, for each entry `(name, b)` of `fs` in order,
a function returning `i32.const b` that is exported as `name`. `decompile_manyConstI32` proves that
the production `Convert.decompile` returns `manyConstAst fs` for every such list. The hypotheses
are a sufficient profile bound, fewer than `2 ^ 32` functions, so that each export index is exact,
and distinct export names, which validation requires. The
proof is by induction over each production list traversal: validation, expression recovery, the
export-order check and field assembly. It does not enumerate fixed counts. The two-function
profile is its two-element instance (`twoConstI32_eq`). Rendering and token-level parsing of
the list are covered below. Lexing the list, lowering and bytes are not covered.

### Rendering any number of exported constant functions

`Silmaril.Wasm.Wax.Full.Decompile.Param.ManyRender` proves `render_manyConstI32`. For every list,
the production `Render.render` of `manyConstAst fs` is `manyConstText fs`: the type line, then each
function's `fnFieldText`. In that text the export name appears exactly as `Render.stringLit`
prints its UTF-8 bytes, escapes included. The proof is one per-field equation (`field_constFn`)
and list induction over the renderer's `mapM`. Whether the parser reads such text back is a
separate question that depends on the names, and is not stated here.

### Parsing the tokens of any number of exported constant functions

`Silmaril.Wasm.Wax.Full.Decompile.Param.ManyParse` proves that the production parser reads the
list back from its tokens. `manyKinds fs` (in `ManyParse.Defs`, proof-free) is the token-kind
sequence of `manyConstText fs`:

* the type line;
* for each function `i`, `#[export = "<name>"] fn f_i: t_0() -> i32 { <-?><digits>; }`, where the
  string token carries the UTF-8 bytes of `name`;
* the end of file.

`parseTokens_manyKinds` holds for every token array whose kinds are `manyKinds fs`, whatever its
locations: production `parseTokens` succeeds, and its result equals `manyConstAst fs` up to
locations. `parseTokens_manyKinds_sameUpToLoc` states the same with `SameUpToLoc`. Names are read
exactly: `f_i`, `t_0` and the export bytes.

Fuel is explicit. `moduleField_fieldKinds` parses one function field at `moduleField` fuel `k + 9`
for every `k`, from any token position, with any suffix. The module theorem runs production
`parseTokens` at its own fuel, `64 × (tokens + 1)`.

The proof steps the production parser through each field's token window, using the fragment
lane's drop-window lemmas (`ParseGrammar` proofs), then inducts over the fields. It needs no
length bound and no distinct names.

The lexer step is stated separately, and is proved below. `ManyPrefix.Defs` states it exactly as
`Task.lexManyConstText fs`: `∃ ts, lex (manyConstText fs).toUTF8 = .ok ts ∧ ts.toList.map (·.tok) =
manyKinds fs`, for every `fs`, with no hypotheses. `ManyPrefix.Thms` composes the proved stages
with that obligation as a hypothesis:

* `parseString_manyConstText_of` takes only the lexer obligation;
* `sourcePrefix_manyConstI32_of` gives the production source prefix of `manyConstI32 fs`, up to
  locations. It adds only the decompiler's own hypotheses: fewer than `2 ^ 32` functions and
  distinct names.

`ManyParse.Tests` also checks that lexer step for representative names, a quote, a backslash and
a non-ASCII character among them, as executable regressions.

The export names' string literals are proved in the lexer lane (`LexInt.StringLit.Thms`), for
every byte list and at any position:

* `stringLit_toList`: `Render.stringLit bytes` is `"`, one `chunk` per byte, `"`. A chunk is the
  byte itself when it is printable ASCII other than `"` and `\`, and `\xHL` otherwise. Every
  byte of a non-ASCII UTF-8 sequence therefore takes the escape branch.
* `string_chunk`: one chunk, verbatim or escaped, with any scalars before and after it. The
  string sub-lexer pushes that byte and moves past the chunk.
* `step_stringLit` and `step_stringLit_utf8`: at any scalar index `pre.length` where the literal
  starts, followed by any scalars, production `Lex.step` emits one `STRING bytes` token spanning
  the literal. For an export name, `bytes` is `name.toUTF8.toList`.
* `run_stringLit`: the same step inside `Lex.run`. It uses one unit of fuel.
* `lex_stringLit`: `lex` of the literal on its own.

The literal is ASCII (`stringLit_ascii`), so it adds exactly its length to the byte offsets.

`LexInt.lexManyConstText` proves `Task.lexManyConstText fs` for every `fs`. The proof chains
production steps through the type line and then each field, and tracks token kinds but not
locations. Each step consumes at least one scalar, so the fuel `lex` supplies is enough.
`Decompile.Param.ManySource.Thms` restates the composed theorems without the lexer hypothesis:

* `parseString_manyConstText` and `parseString_manyConstText_sameUpToLoc` hold for every `fs`;
* `sourcePrefix_manyConstI32` keeps only the decompiler's hypotheses: fewer than `2 ^ 32`
  functions and distinct names.

### An exported binary integer operator

`Silmaril.Wasm.Wax.Full.Decompile.Param.BinOp` is the first profile whose body reads parameters.
`binOpMod t o` has one type `t_0 = [t, t] → [t]`, one function exported as `run`, and the body
`local.get 0; local.get 1; t.o`. `t` is `i32` or `i64`, and `o` is any integer binary operator:
signed and unsigned `div`, `rem` and `shr`, and the rotations, included.

`decompile_binOpMod` proves that the production `Convert.decompile` returns `binOpAst t o`, for
every `t` and `o`:

* the two stack operands are folded into one expression;
* parameters are named `x_0` and `x_1`;
* the body is the infix operator, or the method call `x_0.rotl(x_1)` / `x_0.rotr(x_1)` for the
  rotations.

The proof is an exhaustive finite case analysis followed by kernel evaluation. There are 30
instances: 2 integer types times 15 operators, which are 12 `IntBinOp` constructors with signed
and unsigned `div`, `rem` and `shr` counted separately.
`BinOp.Tests` pins the rendered text of representative operators as executable regressions.
Arbitrary operator trees, rendering and parse-back, lowering and bytes are not covered.

### Any integer operator tree over two parameters

`Silmaril.Wasm.Wax.Full.Decompile.Param.OpTree` generalizes the binary operator profile to nested
expressions. An `OpTree` is a leaf `param k` (`k : Fin 2`) or a node `bin o a b` for any integer
binary operator. `treeMod t (e.code t)` is the exported `[t, t] → [t]` function whose body is the
tree's post-order stack code. `decompile_treeMod` proves that the production `Convert.decompile`
returns `treeAst t e` for every `t` and every tree, with no hypotheses: the body is one nested
Wax expression, `OpTree.wax e`.

The proof runs each production stage that reads the body by induction over the tree:

* the validator's sequence checker (`checkSeq`);
* the typed fold oracle (`foldSeq`), which recovers one term per tree;
* the conversion of terms (`Convert.term` and `assemble`), which keeps every operand explicit
  and emits no statements.

Module-level steps do not depend on the body and are closed by kernel evaluation. The binary
operator profile is the instance `bin o (param 0) (param 1)` (`binOpMod_eq_treeMod`,
`binOpAst_eq_treeAst`). `OpTree.Tests` pins the rendered text of nested trees, parentheses
included, as executable regressions. The following are not covered:

* rendering and parse-back;
* more parameters, other value types, and unary, comparison and conversion operators;
* lowering and bytes.

### Operator trees with constant leaves

`Silmaril.Wasm.Wax.Full.Decompile.Param.CTree.Thms` broadens the operator-tree family. A
`CTree t` leaf is a parameter or a constant `lit b` for any `b : BitVec t.width`. The module is the
same `treeMod t c.code`, whose body is the post-order code with `t.const b` leaves.
`decompile_ctreeMod` proves that the production `Convert.decompile` returns `ctreeAst t c`, with no
hypotheses.

The constant shape is stated explicitly as `litWax t b`:

* the decimal digits of `|b.toInt|`;
* under a unary minus exactly when `b.toInt < 0`;
* with the ascription `(… : i64)` at `i64`.

`intLit_eq_litWax` proves that the production literal printer agrees with it. `OpTree.toC` embeds
the constant-free trees with the same code and AST (`code_toC`, `ast_toC`), and
`decompile_ctreeMod_toC` recovers `decompile_treeMod`. The proof adds a constant case to each of
the operator-tree proof's three inductions. `CTree.Tests` checks the equation, the literal
agreement at signed minima and maxima, and two rendered texts, on a finite sample. Rendering is
proved for every tree's expression, for every bit pattern:

* a single constant leaf (`LexInt.render_litWax`, #8673);
* a constant receiver and constant-receiver rotation (next subsection);
* the total expression equation `render_ctree` built on them (the subsection after);
* the module wrapper `render_ctreeAst`, and decompile followed by render, `decompile_render_ctreeMod`
  (two subsections after).

Lexing and parse-back remain open, as do resolve, lowering and bytes.

### Rendering a constant-receiver rotation

`Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeRender.Thms` states production render equations for
a constant used as a method receiver, for both widths and every bit pattern. `recvText t b`
(proof-free) is the receiver text, which is always parenthesized:

* `(ds)` for a non-negative `i32`, using the parentheses `Render.desc` adds to an integer-literal
  receiver;
* `(-ds)` for a negative `i32`;
* `(±ds : i64)` for an `i64`.

The theorems:

* `recvText_eq`: the receiver text is the lexer lane's `LexInt.leafText t Render.pPostfix b`, plus those
  parentheses exactly for a non-negative `i32`;
* `render_structGet_lit`: the reusable receiver equation, `.x` on a constant;
* `render_rot_lit`: the text of `CTree.bin o (.lit b) c` for a rotation `o`, given any successful
  rendering `s` of the argument.

The proofs reuse `LexInt.render_litWax`. `CTreeRender.Tests` compares the predicted text with
production render on a finite sample. These are render equations only, with no lexer or parser
claim. The next subsection combines them into a total expression render theorem.

### Rendering every operator tree with constant leaves

`Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeText.Thms` states a total render theorem for the
constant-tree family's expressions. `CTree.text p c` (proof-free) extends the lexer lane's
`LexInt.opText`:

* a constant leaf is `LexInt.leafText t p b`;
* a constant rotation receiver is `recvText t b`;
* infix levels, spellings and parentheses are as in `opText`.

`render_ctree` proves that production `Render.expr n p c.wax` prints `CTree.text p c` for every
tree and every precedence. `text_toC` proves that the model is `opText` on the constant-free
trees. The proof reuses `LexInt.render_litWax`, `render_rot_lit` and the shape of the lexer lane's
`render_opTree`. `CTreeText.Tests` compares the model with production render on a finite sample.
The surrounding module's render is in the next subsection. Not claimed: lexing, parse-back,
resolve, lowering, or bytes.

### Rendering every constant-tree module

`Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeModuleRender.Thms` lifts the expression theorem to
the module. `ctreeText t c` (proof-free) is the lexer lane's fixed module prefix
`LexInt.modPrefix t`, then `CTree.text Render.pStmt c`, then `;` and the closing brace.
`render_ctreeAst` proves that production `Render.render (ctreeAst t c)` prints exactly that, for
every type and tree. Composed with `decompile_ctreeMod`, `decompile_render_ctreeMod` gives the
production decompile-then-render text of `treeMod t c.code`. `ctreeText_toC` proves that the text
is the lexer lane's `treeText` on constant-free trees. The proof uses `render_ctree` (module `CTreeText.Thms`, Lean name
`Decompile.Param.render_ctree`) at statement level, plus the fact that a constant-tree
expression never starts with a block. `CTreeModuleRender.Tests` checks decompile followed by
render on a finite sample. Not claimed: lexing, parse-back, resolve, lowering, or bytes.

### Parsing a rendered operator tree back, token level

`Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeParse` proves that production precedence climbing
reads back every token sequence of the renderer model. `OpTree.kinds p e` (in
`OpTreeParse.Defs`, proof-free) models the token kinds the renderer prints for `OpTree.wax e` at
precedence `p`:

* the infix levels `|` 5, `^` 6, `&` 7, shifts 8, `+ -` 9 and `* /s /u %s %u` 10;
* the left operand at the operator's level and the right one a level higher;
* parentheses exactly when the context level is higher than the operator's;
* rotations as `a.rotl(b)` / `a.rotr(b)`.

`expr_opTree_kinds` concerns any token array whose kinds, from position `i`, are `e.kinds p`,
then a token `u` with `Stops p u`, then anything. `Stops p u` means `u` is a closing token or an
operator below level `p`. On such an array, production `Parse.expr` at level `p` consumes exactly
`e.kinds p` and returns `OpTree.wax e` up to locations, with kind `.plain` or `.call`:

* at any locations and with any suffix;
* at explicit fuel `n + 16 · e.size + 16`, as received by `expr` at the call. Showing that an
  enclosing grammar passes this much fuel down is each caller's obligation.

The proof splits a printed tree into a primary and tail items. It steps the production
`exprTail` loop body, which is restated as `etBody` and proved equal by `rfl`, through the items,
and inducts on tree size.

That production render followed by `lex` yields `e.kinds p` remains a separate obligation.
`OpTreeParse.Tests` checks it on complete enumerations: all trees of depth at most 1 over every
operator, and all trees of depth at most 2 over `-`, `*` and `.rotl`. On each, lexing gives
exactly the modeled kinds around the expression, and `parseString` gives `treeAst t e` up to
locations. The lift to the statement, function field and module, including the fuel those
callers pass down, is the next subsection. No full round trip is claimed.

### Parsing the operator-tree module back, and the conditional source prefix

`Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeModuleParse` lifts the expression theorem to the
whole module. `treeKinds t e` (proof-free) models the token-kind sequence of the rendered
`treeAst t e`. `Task.renderLexTree` is what links it to production code:

* `type t_0 = fn(T, T) -> T;`;
* `#[export = "run"] fn f_0: t_0(x_0: T, x_1: T) -> T { <OpTree.kinds 0 e>; }`;
* the end of file.

`parseTokens_treeKinds` proves that production `parseTokens` of any token array with these
kinds, at any locations, returns `treeAst t e` up to locations. The proof adds field-level
parser lemmas for the type line's unnamed parameters, the header's named parameters and the
expression statement, then runs the module loop.

The open step is stated exactly, as `Task.renderLexTree t e`: production `render` prints
`treeAst t e`, and production `lex` reads the text as `treeKinds t e`. With it as an explicit
hypothesis:

* `parseString_render_treeAst_of`: parsing the rendered text gives `treeAst t e` up to
  locations;
* `sourcePrefix_treeMod_of`: the production source prefix (decompile, render, parse) of
  `treeMod t (e.code t)` is `treeAst t e` up to locations.

No other hypothesis is needed. Fuel is discharged inside the proof: the field lemmas give the
expression its local fuel from production `parseTokens`. `OpTreeModuleParse.Tests` checks the
obligation on complete enumerations of small trees, as executable regressions. The render/lex
obligation is now proved for every `t` and `e` by the lexer lane's `LexInt.renderLexTree` (#8658).
`OpTreeSource.Thms` restates both theorems without it, as `parseString_render_treeAst` and
`sourcePrefix_treeMod`. Lowering is not covered.

### Resolving the lowered operator-tree module

`Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeResolve` proves the compile side after lowering.
`treeLowered t e` (proof-free) models the text-level module that production lowering is expected
to produce for `treeAst t e`:

* the type `t_0 = [T, T] → [T]`;
* `f_0` with parameters `x_0` and `x_1`, no locals, export `run`;
* the post-order body `OpTree.tcode t e`: `local.get $x_k` for a leaf, `T.o` for a node.

`resolveToCore_treeLowered` proves that production `resolveToCore` (`Resolve.module_`, then
`Bridge.toCoreModule`) of `treeLowered t e` is exactly `treeMod t (e.code t)`, for every `t` and
every tree, with no hypotheses. Each production traversal of the body is handled by an append
lemma and tree induction:

* sugar expansion and its check;
* `declareRefs` and `labelNames`;
* `Resolve.instrs` under the function's locals;
* `detachHints`;
* `Bridge.toCoreInstrs`.

The module-level steps close by kernel evaluation.

That production lowering of `treeAst t e` yields `treeLowered t e` is checked by
`OpTreeResolve.Tests` on complete enumerations, field by field and instruction by instruction. It
is not proved here: the path through `Lower.lowerModule` reaches `partial` definitions
(`flattenGuarded` among them), whose totality belongs to the lowering lane.

### Resolving the lowered constant-tree module

`Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeResolve` extends the resolver result to trees with
constant leaves. `ctreeLowered t c` (proof-free) is `treeLowered` with body `CTree.tcode c`, in
which a constant `lit b` is `T.const "s"` with `s = Literal.intSpelling b`. The model's treatment
of the AST's constant shape is as follows:

* the unary minus is folded into the spelling, as in `"-5"` and `"-2147483648"`;
* the `i64` ascription becomes the width of `i64.const`.

That production lowering behaves this way is modeled behavior, confirmed by the sample tests
below, not a lowering theorem.

`resolveToCore_ctreeLowered` proves that production `resolveToCore` of `ctreeLowered t c` is
exactly `treeMod t c.code`, for both widths, every bit pattern and every tree, with no hypotheses.
The traversal lemmas are those of `OpTreeResolve`, each with one constant case:

* the resolver reads the spelling as `b.toNat` (`intBits_intSpelling`);
* Bridge maps the unsigned word back to `b` (`toUInt32_toNat_toBitVec`, and the new `UInt64`
  analogue in the proof module).

Unlike `resolveToCore_constLowered`, there is no hypothesis that the literal reader succeeds.
`ctreeLowered_toC` and `resolveToCore_ctreeLowered_toC` recover the constant-free case.

The lowering half is a separately tracked obligation, `Task.lowerCTree t c` (`CTreeLower.Defs`):
every module equal to `ctreeAst t c` up to locations lowers to `ctreeLowered t c`. It is success-only
and has the shape of `Task.lowerTree`. No theorem assumes it, and it is not proved; it belongs to
the lowering lane. `CTreeResolve.Tests` checks it on samples only:

* depth at most 1 over all fifteen operators with parameters and six constants per width;
* depth at most 2 over `-` and `.rotl`;
* pinned constant spellings;
* production lower-then-resolve, compared with `treeMod` by certified-encoder bytes.

### The production pipeline on the operator-tree family, from two explicit premises

`Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreePipeline` composes the stages.
`pipeline_treeMod_of` proves that production `RoundTrip.pipeline` (decompile, render, parse,
lower, resolve, project) returns `treeMod t (e.code t)` itself, for every `t` and every tree,
assuming exactly two open premises:

* `Task.renderLexTree t e` (lexer lane): the rendered text lexes as the modeled tokens;
* `Task.lowerTree t e` (lowering lane, `OpTreePipeline.Defs`): every module equal to `treeAst t e`
  up to locations lowers to `treeLowered t e`. This is success-only.

Decompile, token-level parse-back and resolve/project are proved unconditionally.
`OpTreePipeline.Tests` runs the whole production pipeline on complete enumerations and checks that
it returns the input module.

`Task.renderLexTree` is now discharged by `LexInt.renderLexTree` (#8658).
`OpTreePipelineOfLower.Thms` states the corollary `pipeline_treeMod_of_lowerTree`: the production
pipeline returns `treeMod t (e.code t)` assuming only `Task.lowerTree t e`. That lowering premise
is still required and unproved; it belongs to the lowering lane. This is not a general round
trip:

* it covers only the operator-tree family, as abstract Wasm modules;
* it makes no claim about bytes or other module families.

### The production pipeline on the constant-tree family, from two explicit premises

`Silmaril.Wasm.Wax.Full.Decompile.Param.CTreePipeline` composes the stages for constant trees.
`pipeline_ctreeMod_of` proves that production `RoundTrip.pipeline` returns `treeMod t c.code`
itself, for both widths and every constant tree, assuming exactly two open premises:

* `Task.parseCTree t c` (parser lane, `CTreePipeline.Defs`): every token array whose kinds are
  the lexer lane's `LexInt.ctreeModKinds t c` parses, by production `parseTokens`, to `ctreeAst t c`
  up to locations. It is the constant-tree analogue of `parseTokens_treeKinds_sameUpToLoc`, and
  `parseCTree_toC` proves it on the constant-free trees.
* `Task.lowerCTree t c` (lowering lane, `CTreeLower.Defs`).

Decompile (`decompile_ctreeMod`), render followed by lex (`LexInt.renderLex_ctree`, #8693) and
resolve/project (`resolveToCore_ctreeLowered`) are proved unconditionally. `sourcePrefix_ctreeMod_of`
states the source prefix from the parse premise alone.

This is not a verified round trip until both premises are discharged. It covers only this module
family, as abstract Wasm modules, and makes no claim about bytes. `CTreePipeline.Tests` runs the
production source prefix and pipeline on a small representative suite (both widths, mixed leaves,
signed extrema, constant rotation receivers, depth-3 compositions). That is executable evidence
only.

### Any number of mixed-width constant-tree functions

`Silmaril.Wasm.Wax.Full.Decompile.Param.CTrees` combines the multi-function and constant-tree
profiles. `ctreesMod fs` (proof-free) has a fixed two-type section, `t_0 = (i32, i32) → i32` and
`t_1 = (i64, i64) → i64`. For each entry `(name, ⟨t, c⟩)` of `fs` in order, it has a function of
the type for its width with body `c.code`, exported as `name`.

`decompile_ctreesMod` proves that production `Convert.decompile` returns the explicit
`ctreesAst fs`: the two type fields, then function `i` as `f_i` typed `t_0` or `t_1`, with its own
parameters `x_0` and `x_1`, body `c.wax` and its export attribute. `ctreesMod_valid` gives
`ModuleValid`. The only hypotheses are fewer than `2 ^ 32` functions and distinct export names,
as for `decompile_manyConstI32`.

The per-function steps reuse the single-tree proof facts (`checkSeq_ccode`, `foldSeq_ccode`,
`forest_cterm`). The export bookkeeping is the shared proof module `ParamFuncExports`, which the
constant-function proof now uses as well. `treeMod` and `manyConstI32` have one-type sections, so
they are not instances of this profile. Only decompile is covered: render, lex, parse, lowering,
resolve and bytes are not claimed for this profile. `CTrees.Tests` checks decompile and
validation on a small sample.

### Direct calls through reified operands

`Silmaril.Wasm.Wax.Full.Decompile.Param.Reify` gives a reusable per-expression interface for
decompile. `Reifies C code nt x w` (proof-free) says that, in validation context `C`, `code`
behaves at every production stage as one inline operand of numeric type `nt` that needs no
hoisting:

* production `checkSeq` on `code ++ rest` equals `checkSeq` on `rest` with `nt` pushed, for every
  stack, goal and continuation;
* production `Fold.foldSeq Stack.oracle` pushes the single-value tree `(x, 1)`, for every stack,
  work stack and continuation;
* production `Convert.term` turns `x` into `w` with no hoisted statements or label uses;
* `w` has no block parameters.

`reifies_ctree` proves it for every constant tree in any context whose locals 0 and 1 have the
tree's type, from the existing single-tree facts. `reifies_call` proves it for a direct `call f`
on reified operands when the context gives `f` a function type whose parameters are the
operands' numeric types in order and whose result is exactly one numeric type. The expression is
`f_f(w₁, …, wₙ)` in operand order, and zero operands are included. `reifies_bin` lifts an integer
binary operator over two reified operands, so calls can sit under operators. `fold_reified` and
`forest_reified` give the whole-body consequences.

These are reconstruction guarantees: they fix the stack values, fold tree and Wax expression the
decompiler produces. They are not effect or semantic-equivalence results, and a direct call may
have observable effects. There is no acyclicity premise: decompile does not depend on whether
calls recurse.

Not covered:

* calls whose callee has zero or several results (`reifies_call` requires exactly one);
* operands that need hoisting;
* reference-typed parameters;
* the indirect and tail-call forms, which production rejects;
* module assembly from reified bodies in general (proved for the profile in the next
  subsection), and render, parse, lowering and readback.

`Reify.Tests` checks three things on samples:

* an asymmetric `(i32, i64)` call with a zero-argument operand;
* a self-call;
* one two-result and one zero-result call, each giving a two-statement body rather than one
  inline call. This shows the single-result premise is not vacuous on those samples only.

### Value-typed blocks and `if`

`reifies_block` and `reifies_if` (`Reify.Thms`) extend the reified operands to value-typed
control:

* `block (result t)` is reified as `do T { w }`;
* `cond; if (result t) then … else …` is reified as `if wc => T { wt } else { we }`, with the
  condition at `i32`.

The bodies must be reified at `t` in `C.withLabel [t]`. That is the actual context in which
production validation checks a block body and production `Stack.body` folds it, so nothing about
validation, fold or conversion success is assumed. `reifies_nested` is a kernel-checked instance
in a concrete context: `(if x_0 => i32 { do i32 { do i32 { x_0 } } } else { 7 }) * 2`.

Not covered:

* branches to labels, which give a non-empty label-use list and a polymorphic stack that `Reifies`
  cannot express;
* blocks with parameters, which are forced to statements;
* empty-result blocks, and `loop`;
* module profiles built on this, and render, parse, lowering and bytes.

### Statement prefixes and nested hoisting

`assemble_cut` (`Reify.Thms`) states production's `Convert.assemble` in general, as the proof-free
`cutPre`/`cutOps` (`Reify.Defs`):

* the cut is at the last operand with a non-empty prefix, or past every operand under a folding
  hazard with a foldable kept operand;
* the operands before the cut become statements;
* the node gets one hole per hoisted operand, then the kept expressions.

Its side conditions are explicit: no hole operands and no bodies, full capacity, no block
parameters and no label uses. `cut_noPre` is zero-prefix compatibility. `cut_two` and
`cut_one_hazard` derive the two shapes below. `Reify.Tests` checks hole positions, order and
`select`'s tags against production with a three-operand `select` and a two-argument `call`.

`ReifiesP C code nt x pre w` (`Reify.Defs`) extends `Reifies` with the statements `pre` that
production emits before the expression `w`. `Reifies` is the case `pre = []`
(`reifiesP_of_reifies`, `reifies_of_reifiesP`).

The composition theorems carry prefixes through operators with production's exact
`Convert.assemble` cut, stated by the proof-free `binPre`/`binArg` and `unPre`/`unArg`:

* `reifiesP_bin`, `reifiesP_fbin`, `reifiesP_fcmp`, `reifiesP_icmp`: for two operands without a
  folding hazard, a non-empty second prefix forces the first operand to a statement, read back
  through a hole;
* `reifiesP_funop`: under a float unary operator, a foldable operand joins the prefix.

`forest_reifiedP` gives the function body `pre ++ [w]`. They rest on generic lemmas (`check2`,
`fold2`, `assemble2`, `check1`, `fold1`, `assemble1_hazard`) parametrized by the instruction's
validator step and node equation.

`exHoistLeft`, `exHoistRight` and `exHoistBoth` are kernel-checked nested instances.
`Reify.Tests` checks the same three shapes against production's function body. The `ETree`
module theorem uses it to cover hoisting through every node of its profile, in the next section
under the numeric-signature profile.

### Local writes

`Silmaril.Wasm.Wax.Full.Decompile.Param.Writes` covers `local.set` and `local.tee` on locals
that are already initialized (`⟨.set, num t⟩`), at the level of production validation, the
typed fold and conversion. It makes no claim about semantic equivalence, text or bytes.

**Mismatch with `ReifiesP`.** Production `checkSeq` returns the locals each instruction
initializes (`xs ++ xs'`), and a write contributes `[k]` even when the local is already
initialized. A `local.tee` therefore does not satisfy `ReifiesP.check`. `ReifiesW` records the
written locals `ws` explicitly (`withWrites`), and `reifiesW_of_reifiesP` embeds `ReifiesP` with
`ws = []`. `ReifiesS` is the statement form: the stack and context are unchanged, and the fold
pushes one arity-0 entry.

**Effects.**
* `initLocals_self`: production's context update `C.initLocals [k]` is the identity on an
  initialized local. This is a theorem, not an assumption.
* `checkInstr_localSet` / `checkInstr_localTee`: the exact typed effects. `local.set` is
  `[t] → []`, `local.tee` is `[t] → [t]`, and both record `[k]`.

**Reification.**
* `reifiesS_set`: `code ++ [local.set k]` is the statement `setWax k w`, after the operand's
  prefix.
* `reifiesW_tee`: `code ++ [local.tee k]` is a value of the same type, `teeWax k w`, after the
  operand's prefix.

**Sequencing.** `forest_seq` covers statements followed by a final value. The writes are recorded
in source order, and the forest converts to each statement's prefix and statement, in order.

**Ordering: a structural fold barrier.** A statement's work-stack entry has arity 0. Production
`takeArgs` stops at it (`takeArgs_stmt`), so a later instruction never takes, as an operand, the
statement or any entry pushed before it. These facts are about the fold and conversion structure
only. They do not state that reads and writes keep their meaning:
* `fold_bin_after_stmt`: an `add` after `operand; statement; operand` takes only the last operand
  and gets one hole;
* `exOrder` and `exOrderConv`: the `local.get` before a `local.set` stays a separate statement
  ahead of it, and the `add` has a hole in that position.

Within a write, the operand's prefix is emitted before the statement expression and kept in full.

`exMixed` is a kernel-checked mixed body, `x_1 = x_0 + 1` followed by `tee x_2 = x_1 + x_0`:
* production validation records the writes `[1, 2]`;
* the forest converts to those two statements, in order.

`Writes.Tests` checks production `Convert.decompile` output on the same samples, plus a hoisted
float-literal prefix ahead of a write. These are executable samples, not theorems, and they
check one direction only: they make no round-trip claim.

**Writes inside expressions.** Each operand combinator has a write-tracking form, so `local.tee`
composes inside expressions. `ReifiesP` and its lemmas are unchanged.
* `reifiesW_two`, `reifiesW_hazard`, `reifiesW_one` and their operator instances, plus
  `reifiesW_select` and `reifiesW_call`: validation appends the operands' writes in operand
  order. The fold and conversion are production's, with the same cut as for `ReifiesP`.
* `reifiesW_block` and `reifiesW_if`: production checks a body's writes with `localsOk` and
  records none for the structured instruction. A block's writes are `[]`, and an `if` passes up
  only its condition's writes.
* `exTeeAdd`, `exTeeSqrt` and `exTeeBlock` are kernel-checked:
  * `(tee x_1 = x_0) + x_1`, whose function-body check records `[1]`;
  * `(tee x_1 = 4.0).sqrt()`. A `tee` is not `Convert.foldable`, so the literal under it stays
    inline, where a bare `sqrt(4.0)` hoists it;
  * `do i32 { tee x_1 = x_0 }`.

  `Writes.Tests` checks the same three production bodies.

Not covered:
* writes to uninitialized (non-defaultable) locals, where the context does change;
* calls inside trees that write. Write statements are in the `WTrees` module theorem, and
  nested `local.tee` is in the `TTrees` module theorem, both below.

### Modules whose bodies write locals before their value

`Silmaril.Wasm.Wax.Full.Decompile.Param.WTrees` builds on `ETrees` and `Writes`. A function
(`WFnL`) is a declared-locals `ETree` function with write statements `(k, e)` before its value.
Each statement is `local.set k` of a tree `e`.

`decompile_wtreesModL` proves that production `Convert.decompile` returns `wtreesAstL fs`. Each
function field is:
* the declarations;
* each write's prefix statements and `x_k = w`, in order;
* the value's statements.

`wtreesModL_valid` gives `ModuleValid`. The hypotheses are decidable data conditions: function
count, distinct names, `wlocalsBoundedL`, and `wtypesOkL`. `wtypesOkL` requires each write's local
to exist by the partition `localTy?` with its tree's type, and each value to have the result type.

The module is the shared `bfnMod` of the functions as `BFn`s (`wtreesModL_eq`), so the module
plumbing is the generic `Bodies` layer, described below. Each body:
* reifies every write with `reifiesS_set` on the tree's `ReifiesP` (`reifies_set`);
* composes the writes with the value by `forest_seq` (`wbody_facts`).

Production validation therefore succeeds and records the writes in order. The fold gives one
arity-0 entry per write, then the value. The forest converts to `WFnL.stmts`.

The claim is structural (validation, fold and conversion). There is no semantic preservation and
no text or byte round trip, and writes go only to locals that are already initialized.

`decompile_writes` is a kernel-checked two-function instance:
* a write that reads a local written earlier;
* a write to a parameter;
* a write whose `sqrt(4.0)` operand has its literal hoisted ahead of the write
  (`writesFns_a_body`, `writesFns_b_body`).

`WTrees.Tests` checks the same production output on samples, plus:
* that swapping two writes changes the output;
* that ill-typed or out-of-range writes fail `wtypesOkL` and production validation.

### The shared module layer (`Bodies`)

`Param.Bodies` is the module shape of the `ETree`-based profiles:
* one type per function;
* function `i` of type `i`, with declared numeric locals;
* every function exported in order.

A function (`BFn`) carries its body as data: code, expected fold forest, expected statements.
The generic theorems `decompile_bfns` and `validate_bfns` (in `Proofs/.../ParamBodies.lean`)
prove production `Convert.decompile` and validation from `BodyOk` for each body alone. `BodyOk`
asks three things in production's body context:
* validation succeeds against the result type;
* the fold gives the forest;
* the forest converts to the statements.

The type section, function table, exports, module context and fields are proved once there.
`WTrees` and `TTrees` are instances. `ETrees` keeps its own proof.

### Modules whose trees use `local.tee`

`Silmaril.Wasm.Wax.Full.Decompile.Param.TTrees` gives nested `local.tee` a module theorem.

**Trees.** A `TTree` has these nodes:
* locals and constants;
* integer and float binary operators and comparisons, and `eqz`;
* float unary operators;
* `select`;
* value-typed `block` and `if`;
* `tee k a`.

**Functions.** A function (`TFnL`) has write statements and a value, as in `WTrees`, but over
`TTree`s.

**Conversion and writes.**
* `TTree.pw` is production's cut. `tee k a` keeps `a`'s prefix and gives `teeWax k w`. A `tee`
  is not `Convert.foldable`, so it is never hoisted.
* `TTree.ws` lists the written locals in operand order. A block contributes `[]`, and an `if`
  contributes only its condition's writes, because production records body writes only after
  checking them with `localsOk`.

**Theorems.** `decompile_ttreesModL` proves `Convert.decompile (ttreesModL fs) = .ok (ttreesAstL
fs)`, and `ttreesModL_valid` gives `ModuleValid`. The hypotheses are decidable data conditions:
* `tlocalsBoundedL`;
* `ttypesOkL`: every written local exists with the tree's type, and every value has the result
  type.

**Proof.**
* `reifies_ttree` reifies every well-typed tree as `ReifiesW` through the `reifiesW_*`
  combinators.
* `ws_lt` and `localsOk_ws` discharge production's `localsOk` on nested bodies.
* `tbody_ok` composes the write statements and the value by `forest_seq`.
* The module follows from the generic `decompile_bfns`.

**Instances.** `decompile_tees` is a kernel-checked instance, and `teeFns_stmts` spells out its
statements:
* a `tee` inside a write statement's operand;
* a `tee` of a parameter;
* `(tee x_1 = 4.0).sqrt()`, which is not hoisted;
* a `tee` inside a block.

`TTrees.Tests` checks production output on samples. It covers the hoisting contrast with a bare
literal, and `tee`s of missing locals or with the wrong type, which fail `ttypesOkL` and
production validation.

**Scope.** Structural claims only: no semantic preservation, no text or byte round trip, and
writes only to locals that are already initialized. `TTree` has no calls.

### Modules combining direct calls with `local.tee` and `local.set`

`Silmaril.Wasm.Wax.Full.Decompile.Param.XTrees` combines direct calls with writes. It is a new,
separate profile; `TTrees`, `WTrees` and `ETrees` are unchanged.
* **Trees.** An `XTree` has the `TTree` nodes plus `call j args`, whose operands are `XTree`s
  that may write locals. It also has `iun t o a`, an integer unary operator under the Wasm guard
  `o.valid t`, and `cvt c a`, a numeric conversion from `c.source` to `c.target`. Both were added
  in place: `XTree` is used only inside its own topic, and no existing constructor or example
  changed.
* **Functions.** A function (`XFnL`) has write statements and a value.
* **Module.** The module is the shared `bfnMod`.

**The call step.** `reifiesW_callSig` takes a function-table entry `sigDef s` and write-tracking
operands of types exactly `s.1`. It gives `ReifiesW` with result `s.2`, the operands' writes in
order, and production's general cut. It is `reifiesW_call` with `funcOfDef_sig`. Each operand's
`ReifiesW` gives its conversion, so conversion success is not assumed.

**Theorems.** `decompile_xtreesModL` proves that production `Convert.decompile` returns
`xtreesAstL fs`, and `xtreesModL_valid` gives `ModuleValid`. The hypotheses are decidable data
conditions:
* `xlocalsBoundedL`;
* `xtypesOkL`: every written local exists with the tree's type, every call's operands have
  exactly the callee's parameter types, and every value has the result type.

**Proof.**
* `reifies_xtree` reifies every well-typed tree, mutually with `reifies_xtrees` for call
  operands. It works in any context with the function's locals and the module's function table.
* `ws_lt` and `wss_lt` discharge production's `localsOk` on nested bodies.
* The module follows from `decompile_bfns`.

**Instances.** `decompile_callTees` is a kernel-checked instance, and `callTeeFns_stmts` spells
out its statements:
* `tee` inside call operands;
* a write statement whose tree is a call;
* a recursive call inside a block.

`XTrees.Tests` checks production output on samples. It covers call operand order, and calls with
the wrong arity, to a missing function, or with a `tee` of a missing local, all of which fail
`xtypesOkL` and production validation.

**Integer unary operators in writes.** `decompile_unary` is kernel-checked together with the
earlier `decompile_callTees`. `unaryFns_stmts` spells out its statements:
* `x_1 = clz(extend32_s(x_0))`. The double cast is hoisted ahead of the write;
* `(tee x_1 = x_0).popcnt()`;
* `x_1 = ctz(f_0(tee x_1 = x_0, 3))`.

`XTrees.Tests` adds the hoisting sample and an invalid-width `i32.extend32_s` write, which fails
`xtypesOkL` and production validation.

**Type-changing conversions in writes.** `decompile_conv` is kernel-checked together with the
earlier witnesses. `convFns_stmts` spells out its statements with concrete casts:
* `x_2 = (tee x_1 = x_0 as i32) as i64_s`;
* the cascade `5; _ as i64_s; x_1 = _ as i32`;
* `x_2.clz() as i32`.

`convBad_rejected` covers mismatch rejection. `i32.wrap_i64` on an `i32` local fails
`xtypesOkL`, and production `checkSeq` fails in every context with that local. `cvtWax` reuses
production's `Convert.convert` table, which is not checked independently.

**Scope.** Structural claims only: no semantic preservation, no text or byte round trip, and
writes only to locals that are already initialized.

### Integer unary operators

`Silmaril.Wasm.Wax.Full.Decompile.Param.IntUn` reifies the integer unary operators `clz`, `ctz`,
`popcnt`, `extend8_s`, `extend16_s` and `extend32_s` against production. The `XTrees`
module profile includes them (`XTree.iun`).

**The Wasm guard.** `IntUnOp.valid t` holds when a sign extension's source width is below `t`'s,
and always for the other operators. Under it, production validation types the operator
`[int t] → [int t]` (`checkInstr_intUnOp`). Without it, production `checkInstr` fails
(`checkInstr_intUnOp_invalid`), and so does validation after any operand
(`checkSeq_iunop_invalid`).

**Conversion.** Production's node is `iunopWax` (`node_iunop`), in two forms:
* the double cast `(a as i32) as i64_s` for `i64.extend32_s`;
* the method call `a.name()` otherwise.

**Reification.** `reifiesW_iunop` and `reifiesP_iunop` are the generic hazard lemmas, because
integer unary operators have production's folding hazard. A foldable operand is hoisted
(`unPre`/`unArg`). The double cast is itself `Convert.foldable`, so an enclosing unary operator
hoists it.

**Instances.** Kernel-checked:
* `exClz`: the method form, inline;
* `exPopcntLit`: a hoisted literal;
* `exExtend32`: the double cast;
* `exNestedHoist`: `clz` hoisting the double cast;
* `exInvalidWidth`: `i32.extend32_s` rejected.

`IntUn.Tests` checks the same shapes against production `Convert.decompile` and `validate?`.

**Scope.** Structural claims only: no semantic preservation and no text or byte round trip. In a
module, integer unary operators are covered through `XTrees` (`iun`).

### Numeric conversions

`Silmaril.Wasm.Wax.Full.Decompile.Param.Cvt` reifies every numeric conversion `.convert c` against
production at the instruction level. The `XTrees` module profile includes them (`XTree.cvt`).

**Validation.** Production types `.convert c` as `[c.source] → [c.target]`, with no other guard
(`checkInstr_convert`). On an operand of any other numeric type, validation fails
(`checkInstr_convert_mismatch`, `checkSeq_cvt_mismatch`).

**Conversion.** Production's node is `cvtWax c` (`node_cvt`): a cast `a as T` or a method
`a.m()`, through production's table `Convert.convert`.

**Reification.** `reifiesW_cvt` and `reifiesP_cvt` are the generic hazard lemmas.
* A cast result is `Convert.foldable`, so an enclosing hazard hoists it.
* A method result (`to_bits`, `from_bits`) is not foldable and stays inline.

**What is and isn't checked.** `cvtWax` reuses production's `Convert.convert` table, so the theorems
show that production's node, fold, validation and cut agree with that table. They do not
independently check its contents. `cvtWax_wrap` and `cvtWax_extend` pin the wrap/extend entries to
the concrete casts `as i32`, `as i64_s` and `as i64_u`.

**Instances.** Kernel-checked, all wrap/extend:
* `exWrap` and `exExtend`: inline;
* `exExtendLit`: a hoisted literal;
* `exWrapExtend`: a cast hoisted by an enclosing conversion;
* `exWrapClz`: a cast hoisted by an enclosing integer unary operator;
* `exToBitsWrap`: a method result kept inline;
* `exWrapMismatch`: an `i32` operand of `i32.wrap_i64`, rejected.

`Cvt.Tests` checks the same shapes against production `Convert.decompile` and `validate?`, with
concrete expected casts.

**Scope.** Structural claims only: no semantic preservation and no text or byte round trip.

### Source prefix on the parameter-write subprofile of `XTrees`

`Silmaril.Wasm.Wax.Full.Decompile.Param.XTreeSource` connects the `XTrees` decompiler theorem to
the parse lane's render/lex/parse theorems.

**The import clash.** The two lanes could not previously be imported together. Both defined
`Param.callWax`, so the decompile lane's was renamed `reifiedCallWax`. The parse lane's name is
unchanged and there is no alias.

**The subprofile.** `pwMod t ws e` is fixed by definition:
* one function, exported as `"run"`, of type `(t, t) → t` at an integer type `t`;
* no declared locals;
* writes `(k, a)` with `k : Fin 2`, so to a parameter, where `a` is an `OpTree`;
* an `OpTree` value.

**Theorems.**
* `sourcePrefix_pw` and `roundTrip_sourcePrefix_pw`: production `Convert.decompile` returns
  `xtreesAstL`, `Render.render` prints it, and `parseString` reads it back `SameUpToLoc` that
  AST. There are no further hypotheses.
* `ast_pw` is the bridge: the decompiler's expected AST is the parse lane's
  `boundModuleAst t ((pwStmts ws e).map …)`, by definitional unfolding.
* `pwRep_sourcePrefix` is a kernel-checked representative: `x_0 = x_0 + x_1; x_0;`.

`XTreeSource.Tests` checks the exact rendered text by evaluation.

**Not claimed.** Arbitrary `XTrees` (declared locals, literals, `tee`, calls, conversions), Wasm
reconstruction (lowering, resolution, the Core projection) and semantic equivalence are all
outside this theorem.

### Resolve and Core projection on the parameter-write subprofile

`Silmaril.Wasm.Wax.Full.Decompile.Param.PwResolve` continues the source prefix of `XTreeSource`.

**The lowered target.** `pwLowered t ws e` is an explicit lowered text module: the operator-tree
lane's `treeLowered t e` with body `pwTcode t ws e`. That body is each write's tree code and
`local.set $x_k`, then the value's code.

**Resolve and Core projection.** `resolveToCore_pwLowered` proves that production `resolveToCore`
returns exactly `pwMod t ws e`. There is no lowering premise, and no elaboration or typed
lowering is involved.

**With no writes.** `pwLowered t [] e = treeLowered t e`, and the premise `Task.lowerPw t [] e`
is equivalent to the operator-tree lane's `Task.lowerTree t e` (`lowerPw_nil_iff`).

**The conditional pipeline.** `pipeline_pw_of` proves that production `RoundTrip.pipeline` returns
`pwMod t ws e`. It is strictly conditional on `Task.lowerPw t ws e`, which is not proved:
production `Lower.lowerModule` must give `pwLowered t ws e` on every module equal to the
decompiled AST up to locations. `pipeline_pw_nil_of` states the write-free case from
`Task.lowerTree`.

**Implementation.** The proof reuses the operator-tree lane's resolve lemmas read-only (proof
module `ParamOpTreeResolve`), adding the `local.set` steps. The public theorems mention only
definitions from `Defs` files.

`PwResolve.Tests` checks resolution and the whole pipeline on samples. The lowered module is not
compared exactly, because `Target.Text.Module` has no equality instance.

### Source prefix on the declared-local subprofile

`Silmaril.Wasm.Wax.Full.Decompile.Param.DFn` extends the source-prefix bridge to declared locals.

**The profile.** A `DFn` is one exported `run : (t, t) → t` with:
* `nl` declared locals, all of type `t`, printed as `let x_k: T;`;
* writes `x_k = a` of `OpTree`s to any local;
* a result read `x_r`.

`readAfterWrite` excludes a result read of a declared local that no write targets, so the
profile never relies on Wasm's zero default.

**Theorems.**
* `sourcePrefix_d` and `roundTrip_sourcePrefix_d`: production decompile, `Render.render` and
  `parseString` end `SameUpToLoc` the decompiled AST, with no hypotheses beyond the profile.
* `ast_d`: the AST is the two-parameter `run` module over `dStmts f`.
* `dRep_sourcePrefix` is a kernel-checked representative: `let x_2: i32; x_2 = x_0 + x_1; x_2;`.

**Proof.** Writes reuse the parse lane's `frun_bstmt`, `render_gstmt` and `seg_gstmt`. The
declaration and the read add their own render, lex and cursor steps. The cursors come from the
public `StmtListParse` lemmas (`statement_let_decl`, `statement_ident`) and `frun_expr_ident`.

**Not claimed.** A successful parse-back is not elaboration, lowering, compilation or a semantic
claim. `OpTree` leaves are still parameters, so a declared local is not read inside a tree.

### Resolve and Core projection on the declared-local subprofile

`Silmaril.Wasm.Wax.Full.Decompile.Param.DResolve` continues the declared-local source prefix of
`DFn`.

**The lowered target.** `dLowered f` is an explicit lowered text module with `pwLowered`'s shape,
plus:
* declared locals `dLocals f`: `x_2, …, x_{nl+1}` at type `t`, in declaration order;
* body `dTcode f`: each write's tree code and `local.set $x_k`, then `local.get $x_r`.

**Local name lookup.** Production `Space.resolve` succeeds only on a name that occurs exactly
once. `localName_injective` and `resolve_dSpace` show that `x_k` resolves to `k` in the space
`dSpace n = x_0, …, x_{n-1}`. `dSpace_dLowered` shows that the resolver's local space for
`dLowered f`, the parameter names followed by the declared locals' names, is `dSpace (2 + nl)`.
`valType_dLocals` resolves the declared locals' types in order.

**Resolve and Core projection.** `resolveToCore_dLowered` proves that production `resolveToCore`
returns exactly `dMod f`, for every `DFn`. There is no lowering premise, and no elaboration or
typed lowering is involved. With no declared locals, the target and module are the
parameter-write lane's (`dLowered_ofPw`, `dMod_ofPw`). `dResTwo_representative` is a
kernel-checked example with two declared `i64` locals.

**Implementation.** The proof reuses the operator-tree and parameter-write lanes' proof lemmas
read-only. Tree resolution is restated for any local space in which `x_0` and `x_1` resolve to
`0` and `1` (`resolve_tcode_of`), because `ParamOpTreeResolve.resolve_tcode` fixes the space to
the two parameters. The module payload is computed with the locals list, its name space and the
body abstracted, so the number of declared locals stays symbolic.

**The conditional pipeline.** `pipeline_d_of` proves that production `RoundTrip.pipeline` returns
`dMod f`. It is strictly conditional on `Task.lowerD f`, which is not proved: production
`Lower.lowerModule` must give `dLowered f` on every module equal to the decompiled AST up to
locations. With no declared locals, `Task.lowerD` is `Task.lowerPw` (`lowerD_ofPw_iff`).

**Not claimed.** Nothing states that production lowering produces `dLowered f`. `DResolve.Tests`
checks resolution, its failure on missing or duplicated locals, and the whole pipeline, on
samples.

### Body-independent lowering-driver stages (`BoundLowerDriver`)

`Silmaril.Wasm.Wax.Full.Decompile.Param.BoundLowerDriver` proves, for every integer type and
every body `ws`, the stages of production `Lower.lowerModuleAll` on the two-parameter `run`
module `boundModuleAst t ws` that do not depend on the body:
* `expandSplices`, `checkModule`;
* conditional flattening and `collectEnv`, which gives the empty-body result;
* the feature and compact-import checks;
* signature reuse and `funcRefsOf`;
* `featureAnnotations`;
* the globals-only `lowerFields` pass.

The parameter-write and declared-local subprofiles, and the operator-tree template, all have
this module shape. The proofs reduce production with the body abstract, so none of these stages
inspects the body.

Not covered: the second field pass (elaboration and body lowering), the post-pass scans of the
lowered code, relocation, and any `lowerModule` result.

### The conditional lowering driver (`BoundLowerCompose`)

`Silmaril.Wasm.Wax.Full.Decompile.Param.BoundLowerCompose` reduces production
`Lower.lowerModule (boundModuleAst t ws)`, for every body `ws`, to two premises.
* **`hel`:** the elaboration witness, in the driver's exact environment `boundEnv t` (globals
  cleared, as `funcStep` passes it) and configuration.
* **`hcode`:** the typed-body lowering result, over the driver's actual lanes
  (`(boundFieldCtx t ws).lanes`, definitionally `lanesWith (boundL t)`) and `TypeInfo` with
  `sideRemap` cleared, starting from the real `Fragment.lowerEntry`.

It also needs three explicit post-pass conditions on the lowered code:
* `hrefs`: no instruction type references;
* `hls`: no type references from the locals;
* `hfun`: no `ref.func`. This is separate because `elem_declare` collects `ref.func` targets.

The function field is `boundField t ws` (`BoundShellReloc`).

`lowerModule_pw_of` instantiates the driver on the parameter-write subprofile: the result is the
explicit target `pwLowered`, given `hel` and `hcode` and the postconditions that the code is
`pwTcode` and no locals are allocated.

**Boundary.**
* `hel` and `hcode` are premises: no body totality.
* The conclusions are about `lowerModule` on the AST itself: no relocation and no provenance.
* `hel` and `hcode` are exactly production `funcStep`'s elaboration and body-lowering runs. The
  context, lanes, `TypeInfo`, location and initial state agree definitionally, and the signature
  is `funcSigOf`'s result. The typed-body lane's handoff (#8887) confirms this full-state shape,
  with arbitrary final code and allocation. It does not supply the elaboration result, the store
  or a body-lowering witness for any profile. Both premises stay open.

### The operator-tree instance of the driver (`TreeLowerCompose`)

`Silmaril.Wasm.Wax.Full.Decompile.Param.TreeLowerCompose` plugs the merged typed-body lowering
theorem `mapM_typedAt_entry_code` (`OpTreeCode`) into the conditional driver. For operator trees,
the driver's `hcode`, its code postcondition and its allocation postcondition are discharged.
The remaining premises are elaboration-side.
* **`lowerModule_treeAst_of`:** production `Lower.lowerModule (treeAst t e) = .ok (treeLowered t e)`,
  given:
  * `hel`: elaboration, as `funcStep` runs it, returns `[e.typedAt i c]` and a store;
  * `hty`: `OpTree.TypedInt` for that store;
  * `hd`: the depth bound;
  * the source shape and no-hints facts.
* **`lowerModule_treeAst_wax_of` and `compileCore_treeAst_of`:** at `i = e.wax` and without
  rotations, the source facts are proved (`OpTree.shaped_wax`, `noHints_wax`), leaving `hel`, `hty`
  and `hd`. The second adds resolution and Core projection: `RoundTrip.compileCore` returns
  `treeMod t (e.code t)`.

**Unconditional.** `lowerModule_treeAst` and `compileCore_treeAst` remove `hel`, `hty` and `hd`
for every rotation-free tree of depth at most `99999`. They use the elaboration lane's
`elabFuncWith_shaped_typedInt` (#9003) for elaboration and typing, and `mapM_typedAt_entry_code`
for body lowering.

`TreeLowerCompose.Tests` checks on samples that production elaboration returns exactly
`[e.typedAt e.wax 3]`. That is evidence for the shape of `hel`, not a proof of it. There is no
`SameUpToLoc` quantifier, so `Task.lowerTree` is not discharged.

### Relocation of the two-parameter `run` module (`BoundModuleReloc`)

`Silmaril.Wasm.Wax.Full.Decompile.Param.BoundModuleReloc` gives the shell and body equivalences
needed to apply the conditional driver to a parsed module, which matches `boundModuleAst t ws`
only up to locations.

**Shell.** `sameUpToLoc_boundModuleAst_iff` holds for every body. `p` is `SameUpToLoc`
`boundModuleAst t ws` exactly when `p = boundModuleAstAt t ls bs`, for some shell locations
`ls : BoundLocs` (fourteen of them) and a body `bs` relocation-equal to `ws`. The inversion uses
the shared `ConstReloc` inversions and `exportRunAt`, as `constAstAt_of_reloc` does.

**Body.**
* `lowerEntry_boundSigAt`: the entry state is location-independent.
* `noHints_of_reloc`: a body relocation-equal to a rotation-free `e.wax` carries no hints.

**Still open.**
* The driver stages at `boundModuleAstAt t ls ws` with `ls` symbolic.
* The body premises at the relocated body. For trees, the elaboration lane's `elabFuncWith_of_reloc`
  and `typedInt_of_storeInv`, with `mapM_typedAt_entry_code`.
* The composition into `Task.lowerTree`, which is not claimed.

### The driver at any locations, and `Task.lowerTree` (`BoundLowerAt`)

`Silmaril.Wasm.Wax.Full.Decompile.Param.BoundLowerAt` reproves the conditional driver at the
located shell `boundModuleAstAt t ls ws`, for every shell location and every body
(`lowerModule_boundModuleAstAt_of`). The premises are the same, stated over the located context.
The located context's type-name remapping is the unlocated one (`remap_boundFieldCtxAt`), so the
lowered module is location-free.

For every rotation-free operator tree of depth at most `99999`:
* `lowerTree_of` discharges `Task.lowerTree t e`. Production `Lower.lowerModule` gives
  `treeLowered t e` on every module equal to `treeAst t e` up to locations, which includes the
  parsed one. It combines the shell inversion with the elaboration lane's
  `elabFuncWith_shaped_typedInt` and `OpTree.shaped_of_reloc` at the relocated body, and
  `mapM_typedAt_entry_code`.
* `pipeline_treeMod`: with `LexInt.renderLexTree`, production `RoundTrip.pipeline` returns
  `treeMod t (e.code t)`.

The depth bound is genuine: elaboration and lowering both stop at fuel `100000`. The round trip
is structural, not a semantic claim.

### Constant trees from bytes (`CTreeBytes`)

`Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeBytes` gives the byte entry for constant trees. Any
bytes in the Core binary grammar of `treeMod t c.code` (`decompileBytes_ctreeMod_of_encodes`), or
the production encoder's bytes (`decompileBytes_ctreeMod_of_encoded`), decompile to
`ctreeAst t c`. Composed with `lowerCTree_of`, those bytes render, compile to WAT and read back
through `CoreWat.textCore` as `treeMod t c.code` (`decompileBytes_compileWat_readback_ctree` and
its `_of_encoded` form), for `c.toK.elabDepth ≤ 99998`. Encoder success and canonical re-encoding
are not claimed.

### Constant-tree round trips without a lowering premise (`CTreeRoundTrip`)

`Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeRoundTrip` composes `CTreeEntry`, whose parser
premise `parseCTree_holds` discharges, with `lowerCTree_of`. For every constant tree whose `KTree`
embedding has elaboration depth at most `99998`:
* `pipeline_ctreeMod` and `pipeline_ctreeMod_canonicalReadback`: production `RoundTrip.pipeline`
  returns `treeMod t c.code`, which also reads back through canonical Core WAT;
* `decompile_compileWat_readback_ctree` and `roundTrip_ctree`: production decompile, render,
  `compileWat {} .plain`, then `CoreWat.textCore`, return `treeMod t c.code`.

Byte-level entry and explicit `return` bodies are not covered here.

### Expressions over any local: render, lex, parse (`LTree`)

`LTree N` (`Param.LTree`) is `OpTree` with leaves `x_k` for any local `k`. Its expression
source steps are ports of the `OpTree` ones:
* `LexInt.render_ltree`: the production renderer prints `LTree.wax c` as `ltext p c`;
* `LexInt.seg_ltree`: `Lex.run` reads `ltext p c` as `LTree.kinds p c` before a space, `)`, `.` or
  `;`. Multi-digit leaves such as `x_12` are one identifier (`LexInt.Call.seg_name_of`);
* `expr_ltree_kinds`: production `Parse.expr` reads `LTree.kinds p c`, up to a stopping token, as
  `LTree.wax c` up to locations, with explicit fuel.

The `OpTree` lexing helpers are reused read-only. Statement, function and module composition
(a declared-local profile whose operands read declared locals) are next.

### Declared locals read as operands (`LFn`)

`Silmaril.Wasm.Wax.Full.Decompile.Param.LFn` is a `DFn`-like profile whose writes and result
are `LTree (2 + nl)`: trees that read any parameter or declared local. `decompile_l` gives
production decompile of `lMod f` with no hypothesis beyond the profile, and `ast_l` identifies
the AST as the two-parameter `run` module over `lStmts f` (declarations, writes, value).
`ast_l_dlBody` matches it to the driver seam's parametric body `dlBody` (#9386). `DFn`,
`OpTree` and `BoundBodyParse` are unchanged.

`LFnSource` reads the body back. `sourcePrefix_l` proves that production decompile, render and
`parseString` return a module `SameUpToLoc` the decompiled AST for every `LFn`, and
`roundTrip_sourcePrefix_l` states the same through `RoundTrip.sourcePrefix`. There is no
hypothesis beyond the profile, and no read-before-write premise. The value statement `e;` goes
through production `statement`, which sends a tree starting with an identifier or `(` to the
plain-statement path. Writes use `statement_set` and declarations `statement_let_decl`. The
tree cursors come from `LTreeParse` and the lexer segments from `LexInt.LTree` (#9385). The
kernel-checked representative `lRep` reads a declared local twice inside the result tree. This
is a structural text claim only: it does not cover elaboration, lowering or compilation.

### Constant-tree modules with direct calls

`Silmaril.Wasm.Wax.Full.Decompile.Param.KTrees` assembles whole modules from reified bodies.
`KTree t` adds a direct call `call j a b` to the constant trees. `ktreesMod fs` (proof-free) is the
fixed two-type module of `ctreesMod`, with each function's body the code of its tree and a call
written `a; b; call j`. `ktreesAst fs` writes a call `f_j(a, b)`.

`decompile_ktreesMod` proves that production `Convert.decompile` returns `ktreesAst fs`, and
`ktreesMod_valid` gives `ModuleValid`. The hypotheses are:

* fewer than `2 ^ 32` functions;
* distinct export names;
* the decidable `callsOk fs`: every `call j` in function `i` names an existing function of
  function `i`'s width. Validation needs this to type the call.

There is no acyclicity condition.

Each body is reified in the actual body context of the containing module: the module context
extended with the function's two parameters, in which function `j` has its width's type. The
reification is by induction on the tree with `reifies_ctree`, `reifies_bin` and `reifies_call`.
The module-level steps follow `decompile_ctreesMod`, whose proof is unchanged.
`decompile_selfCall` and `decompile_crossCall` are concrete instances checked by the kernel.
`KTrees.Tests` adds executable sample checks, including a width-mismatched call that fails
`callsOk` and production validation.

Not covered: calls across widths, other callee shapes, render, parse, lowering, and bytes.

### The type section on numeric signatures

`Silmaril.Wasm.Wax.Full.Decompile.Param.NumSig` is shared infrastructure for profiles whose
functions have their own signatures. A `NumSig` is a single-result numeric signature
`(params, result)` over `i32`, `i64`, `f32` and `f64`. `sigRec s` is its final, supertype-free
rec group, and `sigDef s` is the rolled definition.

For every list, duplicates included, and in any context:

* `typesCheck_sigs` and `types_sigs`: production `typesCheck?` and `defaultCheckers.types?`
  return exactly `sigs.map sigDef`;
* `type_sigs`: index `i < 2 ^ 32` looks up `sigs[i]?.map sigDef`;
* `funcOfDef_sig`: production `funcOfDef?` returns `(nums params, nums [result])`;
* `funcBody_local`: in a body context, local `k` is parameter `k`.

`types_exSigs`, `type_exSigs_dup` and `funcOfDef_exSigs_2` are kernel-checked instances on
`(i32, i64, f64) → i64`, `(f32) → f32`, `(i32, i64, f64) → i64`. `reifies_local` (`Reify.Thms`)
reifies a local of any numeric type from its context entry.

Not covered: reference types, multi-value results, type references, and a decompile profile
built on this, which is a separate change.

### Numeric-signature modules with direct calls

`Silmaril.Wasm.Wax.Full.Decompile.Param.ETrees` builds on `NumSig` and `Reify`.

**The profile.** Each function has its own single-result numeric signature, and a body `ETree`
made of these kinds of node:

* locals;
* integer constants and operators;
* direct calls whose operands may have different types;
* value-typed `block` and `if`, which never branch to their labels;
* float binary operators, as the explicit `fbinWax` (`reifies_fbin`);
* float comparisons with an `i32` result, as the explicit `fcmpWax` (`reifies_fcmp`);
* float unary operators on non-foldable operands, as `funopWax` (`reifies_funop`). On a foldable
  operand production hoists it. `term_funop_foldable` and `forest_funop_foldable` state that
  output exactly at the conversion level;
* statement prefixes through every node of the profile: `ETree.pw` computes each tree's prefix
  and expression by production's cut:
  * `binPre`/`binArg` at binary operators and comparisons;
  * `unPre`/`unArg` at float unary operators;
  * unchanged through `eqz` (`reifiesP_eqz`);
  * the general cut over `select` and call operands (`reifiesP_select`, `reifiesP_call`);
  * inside block and `if` bodies, with the `if` condition's prefix passed up (`reifiesP_block`,
    `reifiesP_if`).

  A body's field statements are `ETree.stmts = pw.1 ++ [pw.2]`. The proof reifies every
  well-typed body with `ReifiesP`;
* declared numeric locals (`EFnL`, `etreesModL`, `decompile_etreesModL`, `etreesModL_valid`):
  * the local index partition `localTy?` (`localTy_eq`) reads index `k < np` as parameter `k` and
    `np + j` as declared local `j`;
  * production `localsCheck?` sets every numeric local (`localsCheck_nums`);
  * a function field is `declsOf np ls` (one `let x_{np+j}: T;` per declared local, in order)
    followed by the body's statements;
  * the original theorems are the case with no declared locals (`embedL`);
* integer comparisons and `eqz` with an `i32` result, and the untyped numeric `select`
  `c ? a : b`, as `icmpWax`, `eqzWax` and `selectWax` (`reifies_icmp`, `reifies_eqz`,
  `reifies_select`);
* float constants, as the explicit `floatWax t b` (`FloatLit.Defs`). `floatLit_eq_floatWax`
  proves that this is production `Convert.floatLit`: the magnitude literal, under `-` exactly
  when the sign bit is set, ascribed at `f32`. `reifies_float` reifies it in any context.

`etreesMod fs` has one type per function, with function `i` at type `i`; duplicates are allowed.
`etreesAst fs` is the explicit expected AST.

**The theorems.** `decompile_etreesMod` proves that production `Convert.decompile` returns
`etreesAst fs`, and `etreesMod_valid` gives `ModuleValid`. The hypotheses are explicit data
conditions:

* fewer than `2 ^ 32` functions;
* distinct export names;
* `paramsBounded`: fewer than `2 ^ 32` parameters per signature;
* the decidable typing check `typesOk`, under `ETree.ty?`.

There is no acyclicity condition, and nothing about the output or success is assumed.

**The proof.** Each body's context is the one production `funcCheck` and `Stack.funcState?` build
from the type section's own definitions. In it, local `k` is parameter `k` and function `j` has
its signature. Every well-typed body is reified by `reifies_local`, `reifies_int`, `reifies_bin`,
`reifies_call`, `reifies_block` and `reifies_if`. The reification holds in any context with
those locals and that function table, which covers block and `if` bodies in `C.withLabel [t]`.

`decompile_hetero`, `decompile_recursive`, `decompile_control` and `decompile_floats` are
kernel-checked instances:

* a call with `i32`, `i64` and `f64` operands;
* recursive calls, including a zero-argument self-call;
* nested blocks and `if`s around recursive calls;
* negative, infinite, NaN and subnormal float constants;
* all seven float binary operators, nested, at both widths (`decompile_fops`);
* float comparisons as an `if` condition and as `i32` operands (`decompile_fcmp`);
* integer comparisons, `eqz` and `select` at `i32`, `i64` and `f64` (`decompile_select`);
* nested float unary operators on operators, locals and calls (`decompile_funop`);
* hoisted and inline bodies in one module (`decompile_hoist`);
* nested hoisting with production's cascade, through binary operators, comparisons, `i32`
  arithmetic and unary chains (`decompile_nested`, with `nestedFns_right_stmts`);
* a prefix through `eqz` (`decompile_eqzPrefix`, with `eqzPrefixFns_stmts`);
* prefixes through calls, `select`, blocks and `if` (`decompile_nodePrefixes`);
* declared locals with the index partition, declarations before the body (`decompile_locals`,
  `localsFns_a_body`). `ETrees.Tests` adds
executable samples, including ill-typed modules that fail `typesOk` and production validation.

Not covered: reference-typed or non-defaultable locals and writing locals (`local.set`,
`local.tee`; covered by the `WTrees` and `TTrees` profiles, above, but not this one); integer unary
operators,
float text readback, multi-value results,
conversions, branches to labels, parameter blocks, loops, render, parse, lowering, and bytes.

### Source read-back of `ETree` blocks in operand position (`EBlock`)

`Silmaril.Wasm.Wax.Full.Decompile.Param.EBlock` is the first render and parse result for
`ETrees`. `BTree` is a bounded subprofile at one integer type: the parameters `x_0` and `x_1`,
integer binary operators, and value-typed blocks `do T { e; }` used as operands. `bMod t e` is the
one-function `ETree` module `run : (t, t) → t` with body `e`.

* `decompile_b`: production decompile returns `bAst t e`, with no hypotheses. `ast_b` identifies
  it as the two-parameter `run` module whose body is the single statement `e`.
* `sourcePrefix_bt` and `roundTrip_sourcePrefix_bt`: production render and `parseString` read
  the text back `SameUpToLoc` that AST, for **every** `BTree`, rotations included.

**Rotations** print as the method call `a.rotl(b)`. A block receiver is printed bare,
`do T { … }.rotl(b)`, and a statement starting with one is parenthesized. The parse uses the
shared loop's `.name` and call items, which `exprTail_kind` moves to a `.block` operand. No new
parser cursor is needed; fa018288 confirmed this on #8720. `bRot_sourcePrefix` is a
kernel-checked representative with a block receiver.

**No source-side bound remains.** The earlier `NoRot` and `Ok` statements stay as corollaries.
Blocks may appear anywhere:

* as either operand of an operator. A right operand may be a bare block, as in
  `x_0 - do i64 { … }`, or be headed by one;
* at the head of any operator chain. The body statement is then parenthesized, as
  `Render.stmts` prints it;
* nested inside other blocks;
* as a whole block body, or as the whole function body. Production `stmtList` reads a bare
  `do T { … };` as a block item followed by `;`.

The first statements, `sourcePrefix_b` and `roundTrip_sourcePrefix_b`, are kept as corollaries.
They take the more restricted `BTree.Ok` (no rotations, no right operand led by a block) and a
body that is not a bare block.

**Seam.** The proof is a strong induction on size with two claims:

* `expr` on a tree;
* `blockInstr` on `do T { b; }`.

It reuses these parser-lane cursors read-only:

* `BlockOperandParse.operand_block` and `exprTail_kind` (#9429);
* `ExprTailKind.frun_exprTail_items_any` (#9433), the operator loop whose operand parses may
  report any kind;
* `BlockParse.blockInstr_do_typed`, and `StmtBlockParse.stmtList_blk` with `BlkSeq`
  (`blockSemi` for a bare block followed by `;`);
* `CTreeLeafParse.operand_paren_any` and `exprTail_stops_at`;
* the two-parameter shell: `render_boundModule`, `lex_boundStmtModule`, and
  `BoundBlkParse.parseTokens_boundBlk` (#9432) for a `BlkSeq` body.

The lexer steps over a block's newline and indentation with the production whitespace steps.
Three representatives are kernel-checked, each with its exact printed statement:

* `bRep_sourcePrefix`: a nested bare block heading a parenthesized chain;
* `bRight_sourcePrefix`: a bare block as a right operand;
* `bBody_sourcePrefix`: a bare block as the whole function body.

Not covered: the other `ETree` constructors, multi-function modules, rotations, lowering and
bytes. A source theorem is not byte recovery.

### Resolve and Core projection of the `BTree` lowered target (`BTreeResolve`)

`Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeResolve` gives the explicit lowered target of
`bMod t e`: `btLowered t e`, with body `btTcode t e`. This is the operator-tree target's type and
function with no declared locals. A block `do T { b; }` is one unlabelled `block` with value
block type `T` around `b`'s code.

* `resolveToCore_btLowered`: production `resolveToCore` of the target returns exactly
  `bMod t e`, for every `BTree`. It has **no premise** and involves no elaboration.
* `pipeline_bt_of`: production `RoundTrip.pipeline (bMod t e)` returns `bMod t e`. It is
  conditional on `e.NoRot` and on the **explicit lowering premise** `Task.lowerBT t e`: every
  module `SameUpToLoc` the decompiled AST lowers to exactly `btLowered t e`. The premise is not
  proved here. Discharging it needs block elaboration (`Param/BTreeElab`, a separate lane) and
  typed-tree lowering.
* `bBody_block_not_flat` is a kernel-checked case: `do i32 { x_0 + x_1; }` resolves to Core
  `block (result i32) [local.get 0, local.get 1, i32.add]`. That differs from the flat tree's
  module, so the block is not erased.

These are structural claims about resolve and Core projection. They make no semantic or byte
claims.

### Production typed-tree lowering of `BTree` bodies (`BTreeLowerBody`)

`Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeLowerBody` is the typed-body lowering half of
`Task.lowerBT`. `BTree.LowTyped T t e ti` is the contract with elaboration:
* parameters, non-rotation infix operators and rotations (`a.rotl(b)`) have `KTree.LowTyped`'s
  shapes; the rotation step is the existing `KTreesLowerBody.lowerAt_rot`;
* a block is `.block none ⟨[], [T]⟩ ⟨[j], l⟩` with a `LowTyped` body `j` and empty hints. This
  is the typed shape of `BlockElab.elabAt_block`.

`lowerAt_bTree` proves that production `lowerAt (lanesWith L) n` on a `LowTyped` body returns
exactly `btTcode t e`, with the state unchanged, at every `n ≥ e.depth + 2`. It holds from any
state that binds both parameters to themselves, with no premise on the type remap.
`lowerWith_bTree` gives the same at `Lower.dispatchFuel`. `lowerAt_bTree_blk` shows that a typed
block lowers to one `block (result T)` around its body's code, not to the flat body.

The block step goes through the control lane, which is first in `lanesWith`:
* `blockTypeOf` reads the declared result;
* `inside none` restores the label scope around the body's `lowerSeq`.

Not covered: elaboration (`Param/BTreeElab`, another lane) and the located driver wrapper that
discharges `Task.lowerBT` from the two.

### The located lowering driver for `BTree` (`BTreeLowerAt`)

`lowerBT_of (t e) (hr : e.NoRot = true) (hd : e.depth + 2 ≤ Lower.dispatchFuel) :
Task.lowerBT t e` proves that production `Lower.lowerModule` returns exactly `btLowered t e` on
every module `SameUpToLoc` the decompiled AST `bAst t e`.

The bound `hd` is shared by both production dispatchers. It gives elaboration's
`e.depth ≤ 99999` and lowering's `e.depth + 2 ≤ Lower.dispatchFuel`. Elaboration's half is real:
`Elab.elabAt` stops at fuel `100000`. Lowering's half is no longer needed. `lowerAt` falls back to
an input-derived budget when its fuel runs out, and `Lower.Total.lowerAt_lanesWith` says
`lowerAt (lanesWith L) n i = lowerWith (lanesWith L) i` at every fuel `n`. A lowering lemma at
fuel `e.depth + 2` therefore holds for `lowerWith` with no bound.

The proof composes:

* the shell and location inversion `sameUpToLoc_boundModuleAst_iff`;
* production elaboration at the located signature, with `LowTyped` (`elabFuncWith_bTree_lowTyped`,
  #9459);
* typed-body lowering from the canonical entry bindings (`lowerWith_bTree`, #9455);
* the located driver `lowerModule_boundModuleAstAt_of`.

The output is identified with `btLowered` under the identity type-name remap.

### The production pipeline on `BTree` modules (`BTreePipeline`)

`pipeline_bt (t e) (hr : e.NoRot = true) (hd : e.depth + 2 ≤ Lower.dispatchFuel)` proves that
production `RoundTrip.pipeline (bMod t e)` returns `bMod t e`. It composes `pipeline_bt_of`
(source prefix, lowering and the exact Core resolver `resolveToCore_btLowered`) with
`lowerBT_of`. `pipeline_bt_representatives` instantiates it on three representatives: a block as
a right operand (`bRight`), a bare-block body (`bBody`), and a nested bare block heading a chain
(`bRep`). The round trip is structural; there is no semantic or byte claim.

### Rotation-free `BTree` from bytes back to Core (`BTreeBytes`)

**Byte entry, with no hypothesis on the tree.** Production `Convert.decompileBytes` reads bytes
of `bMod t e` as `bAst t e`:

* `decompileBytes_bMod_of_encodes` covers any bytes in the Core grammar (`Encodes`);
* `decompileBytes_bMod_of_encoded` covers the production encoder's bytes, whenever
  `encodeModule?` succeeds.

The decoder's locals limit is discharged, because the module declares no locals.

**From bytes to Core.** `bytes_compileCore_bt` (and `…_of_encoded`) continue through production
render and `parseString` to `RoundTrip.compileCore`, which returns `bMod t e` itself. The
premises are `e.NoRot` and the shared bound `e.depth + 2 ≤ Lower.dispatchFuel`. The theorem
composes `sourcePrefix_noRot`, `lowerBT_of` and `resolveToCore_btLowered`.

`BTreeBytes.Tests` checks the whole chain by `#guard` on `bRight`, `bBody` and `bRep`, as
executable samples: encode, decompile, render, parse, `compileCore`, and re-encode to the same
bytes.

**Not proved here:** encoder success, and so the exact-bytes fixpoint. Encoder success is
`BTreeEncode` (below). The fixpoint is a separate slice. There are no arbitrary-byte claims and no
semantic claims.

### The production encoder on `BTree` modules (`BTreeEncode`)

`bMod_eq_xtreesModL` shows that `bMod t e` is the one-function `XTrees` module of `btFn t e`, with
body `e.toX t`, where a block becomes `XTree.block`. The merged `XTree` encoder lane already
handles blocks (`XTreeEncode`: `encBlockType_num`, `encInstrs_xtree_bound`).

`bMod_encodeModule_ok` proves that production `encodeModule?` succeeds whenever
`e.encBound + 16 < 2 ^ 32`. This is the real code-section bound (`codeBound_btFn`), where
`e.encBound` is the encoder lane's `xBound` of the embedded tree (`xBound_toX`). The type and
export bounds are evaluated, and the locals premise follows from the code bound.

`bMod_encode_decompileBytes` adds that production `decompileBytes` reads those bytes as
`bAst t e`. `bMod_encodeModule_ok_representatives` checks encoder success on `bRight`, `bBody`
and `bRep` in the kernel.

The exact-bytes fixpoint (re-encoding the recovered module) is a separate slice.

### The rotation-free `BTree` exact-bytes fixpoint (`BTreeBytesFixpoint`)

`bMod_bytes_fixpoint` is a chain of production stages that ends in the same bytes it started
from:

* the production encoder writes `bs`;
* `decompileBytes` gives `bAst t e`;
* render and `parseString` give `p`;
* `compileCore p` gives a module `m` with `m = bMod t e`;
* re-encoding `m` gives the same `bs`.

The premises are `e.NoRot`, the shared fuel bound `e.depth + 2 ≤ Lower.dispatchFuel`, and the
encoder's code-section bound `e.encBound + 16 < 2 ^ 32`. `bMod_bytes_fixpoint_representatives`
checks it in the kernel on `bRight`, `bBody` and `bRep`.

The fixpoint covers encoder-produced bytes only; it says nothing about other `Encodes` forms. It
makes no semantic claim.

### I4: the located lowering driver for the all-`i32` `if` model (`IteLowerAt`)

`lowerIT_of_all (c a b) (hd : iDepth c a b + 2 ≤ Lower.dispatchFuel) : Task.lowerIT c a b`
proves that production `Lower.lowerModule` returns exactly `itLowered c a b` on every module
`SameUpToLoc` `iAst c a b`, for every tree triple, **rotations included**. Its only premise is the
fuel bound. The earlier `lowerIT_of`, under `iNoRot`, is a corollary.

Rotations need no extra lemma:

* `BTree.shaped_of_reloc_all` (#9533) gives the subtrees' shapes;
* #9534's located `elabFuncWith_ite` elaborates them;
* the shape-generic bridge `lowTyped_typedAt` and `lowerAt_rot` handle the rotation's lowering.

`lowerIT_rot_representative` checks a rotated condition in the kernel, with its exact lowered code
`local.get; local.get; i32.rotl; if (result i32) …`. The shared bound covers I2's elaboration (`iDepth ≤ 99998`) and the subtree lowering
(`depth + 2 ≤ 99999`).

The typed-body step is discharged by I3's `lowerAt_i32_if` (`IteTopLower`), whose statement is
`IteLowAt` up to argument order. `iteLowTyped_of_lowAt` turns it into the driver's contract
`IteLowTyped`. The driver-side obligations are:

* `LowTyped` at I2's exact cell offsets, through the merged bridge `BTree.lowTyped_typedAt`;
* `lowerWith = lowerAt dispatchFuel`;
* the entry's `retLabel = none`.

`lowerIT_of_typed` is the same theorem with the contract as an explicit premise.

The proof composes:

* #9534's `located_of_sameUpToLoc` and located `elabFuncWith_ite`;
* the subtrees' shapes (`BTree.shaped_of_reloc_all`) and absence of hints from relocation;
* the located driver `lowerModule_boundModuleAstAt_of` (#9470);
* an output identification with `oneFuncLowered`.

### Production compile and byte round trip, rotations included (`IteWriterAll`)

`Param.IteWriterAll.Thms` re-composes the writer theorems of `Param.OneFuncWriter` (#9563) with
`lowerIT_of_all` in place of `lowerIT_of`, so none of them needs `iNoRot`:

* `toOutput_writer_ite_all`: production `toOutput`, the writer and decoding on every located
  module of `iAst c a b`;
* `compile_ite_of_parse_all` and `compile_iModText_all`: production `Pipeline.compile` gives the
  framed bytes, which decode to `iMod c a b` and decompile to `iAst c a b`;
* `compile_roundTrip_ite_all`: any bytes encoding `iMod c a b` decompile and render to `str`, and
  `compile` maps `str` to bytes that decode to the same Core module.

Each keeps the writer's real size bound on the code section. It also keeps the **remaining fuel
bound** `iDepth c a b + 2 ≤ Lower.dispatchFuel`, a bound on production dispatch fuel that is to be
dropped once the production fuel work lands. The writer files are reused read-only; their
internal `compile_of_parse` is restated in the proof module.

### Byte entry for the operator-tree family

`Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeBytes.Thms` lifts `decompile_treeMod` to the byte
front end, the same way the constant template's byte entry does:

* `treeMod_valid` and `treeMod_withinLocalsLimit` are the side conditions, with no hypotheses;
* `decompileBytes_treeMod_of_encodes`: production `Convert.decompileBytes` reads any bytes that
  encode `treeMod t (e.code t)` in the Core binary grammar (`Binary.Core.Encodes`) as
  `treeAst t e`;
* `decompileBytes_treeMod_of_encoded` does the same for the output of the production encoder
  `encodeModule?`, assuming it succeeds.

The proofs reuse the reader's completeness (`decode?_eq_some_iff'`, `Input.ofBytes_complete`) and
the encoder's soundness (`encodeModule?_sound`). Not claimed:

* encoder success. That fails for large enough trees, because `encU32` rejects sizes of `2^32` or
  more. A bounded definedness result belongs to the bytes lane;
* byte canonicalization;
* lowering.

`OpTreeBytes.Tests` runs the encoder and the byte front end on complete enumerations, as
executable regressions.

### Every accepted byte encoding, from the Core round trip (`PipelineBytes`)

`Silmaril.Wasm.Wax.Full.Decompile.PipelineBytes` composes the Core round trip with the certified
decoder once, for every Core module. Before this, each family proved byte entry, encoder
fixpoints and canonicalization separately (`KTreesCanon`, `BTreeBytesFixpoint`,
`ConstBytesSourceCompile`, …).

`RoundTrip.BytesClosed m` says the following for **every** `b` with
`decodeModule b = .ok m`:
* production `decompileBytes`, render and `parseString` give a source module `p`;
* `compileCore p = .ok m`;
* re-encoding equals `encodeModule? m`, which is `Binary.Core.canonical? b`.

The theorems are:
* `bytesClosed_of_pipeline`: `pipeline m = .ok m` implies `BytesClosed m`.
* `pipeline_iff_bytes`, `pipeline_of_bytesClosed`: for any accepted encoding `b` of `m`,
  `pipeline m = .ok m'` holds exactly when the production stages from `b` compile back to `m'`.
  So the Core and certified-byte entry points are equivalent.
* `bytesClosed_encoded`: given encoder success `encodeModule? m = .ok bs`, every accepted
  encoding re-encodes to exactly `.ok bs`, and `canonical? b = some bs`.
* `bytesFixpoint`: given encoder success and the locals limit, the encoder's own bytes decode
  as `m`, round-trip to `m`, and re-encode to themselves, which are canonical.

`BytesClosed` states agreement, not success. If the encoder fails on `m` (for example a size
past the `u32` range), re-encoding fails too and `canonical? b = none`. Positive bytes come only
with encoder-success evidence, as in `bytesClosed_encoded` and `bytesFixpoint`.

None of these generic theorems has a fuel or size premise. Equal canonical outputs for two encodings correspond
exactly to equal decoded modules, by `Binary.Core.canonical?_eq_iff`. Raw byte equality is not
claimed.

`Param.PipelineBytes` instantiates the closure for every family with a Core fixed point:
* the `i32`, `i64` and `f32` constants;
* `treeMod` operator and constant trees;
* `KTree` modules with calls (any number of functions);
* `pwMod`, `dMod` and `lMod` (parameter writes, declared locals, local operands);
* rotation-free `BTree`.

Each instance keeps its family's premises. Some are syntactic (`NoRot`, `callsOk`, distinct
names), and the function count below `2 ^ 32` is a genuine Wasm limit. The depth caps
(`≤ 99997`, `≤ 99998`, `≤ 99999`, `elabDepth ≤ 99998`, and `BTree`'s `e.depth ≤ 99998`) are
**not** genuine size bounds. They are the production dispatch fuel (`Lower.dispatchFuel =
100000`) written in terms of depth, inherited from the families' Core theorems. They are tracked
for removal with the production dispatch-fuel work, and the instances lose them when the Core
theorems do.
`PipelineBytes.Tests` checks the closure on the padded, non-canonical `KTree` sample, and recovers
the Core fixed point from that one encoding.

**Remaining feature families.** The closure applies as soon as a family has a Core fixed point.
The open work is to get those fixed points:
* **Rotations.** Every tree family still assumes `NoRot`; `Task.lowerTree` with rotations is open
  work.
* **The all-`i32` `if` model.** I0–I4, R, V and W are proved separately. #9746 (merged) gives the
  single-`if` lowering driver with rotations (`lowerIT_of_all`). #9761 (open) composes it into
  production compile and a decoded-byte round trip without `iNoRot`, still with the fuel bound
  `iDepth + 2 ≤ Lower.dispatchFuel`. Neither is a `RoundTrip.compileCore`/`pipeline` fixed point,
  so the model is not yet an instance of `BytesClosed`.
* **Partial families.** `XTrees` (calls with `local.tee`/`local.set`) and `ETrees`
  (numeric-signature modules with mixed-type calls, value blocks/`if` and float operators) prove
  decompile, source and encoder stages, but have no unconditional Core fixed point. Neither do
  integer unary operators (`IntUn`), conversions (`Cvt`), `f64` bodies, or a trailing `return`.
* **Globals.** The immutable `i32` constant global (`gConstI32`) is an instance with no premise
  (`bytesClosed_gConstI32`), and `gConstI32_bytesClosed_encoded` adds encoder success. So every
  accepted encoding re-encodes to `.ok bs`, with `canonical? = some bs`. Other global shapes
  (`i64`, untyped, exported, mutable) have no Core `pipeline` fixed point yet.
* **Module shape.** Apart from `KTree`/`CTree`, the families are one exported `run` function with
  no imports, memories, tables, data, element segments or start function. Composing over function
  lists or other sections is not done.
* **Control flow.** Branches (`br`, `br_if`, `br_table`), `loop`, `select`, memory instructions,
  reference/GC instructions and SIMD have no decompile round trip.
* **Outside the decoder and AST.** Names and other custom sections, threads, stack switching, and
  the other features listed under *What the target decoder and AST do not cover*.
* **Exact export order.** Production `decompile` rejects every module whose exports are not in
  field order. `ExportNormalize` covers such modules only through explicit normalization, so the
  output's export order can differ observably from the input's. A round trip that preserves the
  original order (for example a module-level export list in Wax) remains open; no `Convert`
  change is planned or claimed.

### One immutable `i64` constant global (`GlobalConstI64*`)

`gConstI64 b` is the `i64` twin of `gConstI32 b`: one `() → i64` type, one immutable `i64`
global initialized by `i64.const b`, and one exported `run` whose body is `global.get 0`. For
every `b : BitVec 64` (both signs, the signed minimum included) and with **no premise**, in
particular no fuel premise:
* `gConstI64_pipeline`: production `RoundTrip.pipeline (gConstI64 b) = .ok (gConstI64 b)`;
* `bytesClosed_gConstI64` (`bytesClosed_of_pipeline` on that fixed point) and
  `gConstI64_bytesClosed_encoded`: the encoder returns some `bs`, and every decoder-accepted
  encoding goes through decompile, render, parse and `compileCore` back to the module,
  re-encodes to exactly `.ok bs`, and has `canonical? = some bs`;
* `gConstI64_bytes_roundTrip`: the encoder's own bytes, with every stage named.

The decompiled initializer is the unascribed literal, `const g_0: i64 = <digits>;`, as for
`i32`; the text differs from the `i32` one only in the two type names. The stages are:
* `Param/GlobalConstI64/Thms`: decompile, encoder success, byte entry, render, parse and the
  located source prefix (`sourcePrefix_gConstI64_located`);
* `LexInt/GConstI64/Thms`: production `lex` of the rendered text. The `i32` chunk-step lemmas
  are reused;
* `Param/GlobalConstI64Lower/Thms`: checked elaboration of the initializer against `i64`, the
  `.global` step at `i64` (`lowerField_global_i64`), the body `g_0` against `() → i64`, both
  field passes, `lowerModuleAll`, and `resolveToCore`;
* `Param/GlobalConstI64RoundTrip/Thms`: the compositions above. `Tests` checks the statements,
  including at `±2⁶³`-range values, and that a non-canonical encoding of `gConstI64 42`
  (canonical bytes plus an empty custom section) has the canonical bytes as its `canonical?`.

The only step that differs in kind from `i32` is elaboration: a magnitude above `0xFFFFFFFF`
is a `.largeInt` literal, not `.number`, and `check` settles both to `i64`. Not covered:
mutable, untyped or exported globals, `f32`/`f64` globals, and initializers other than one
literal. The instance lives in `GlobalConstI64RoundTrip`, not `Param.PipelineBytes`; the two
modules can be imported together.

### The `i32` constant global with an optional export (`GlobalConstExp*`)

`gConstI32Exp b exp` is `gConstI32 b`, with the export list replaced by
`(exp.map (· ↦ global 0)).toList ++ ["run" ↦ func 0]`. For `exp = none` it is `gConstI32 b`
(`gConstI32Exp_none`, by `rfl`). For every `b : BitVec 32` and every `exp`:
* `gConstI32Exp_pipeline (hexp : exp ≠ some "run")`: production
  `RoundTrip.pipeline (gConstI32Exp b exp) = .ok (gConstI32Exp b exp)`. The `none` case is
  the merged `gConstI32_pipeline`;
* `bytesClosed_gConstI32Exp` (`bytesClosed_of_pipeline` on that fixed point) and
  `gConstI32Exp_bytesClosed_encoded`, in the shape of `gConstI32_bytesClosed_encoded`. The
  latter also takes `hsz : ∀ n, exp = some n → n.utf8ByteSize + 14 < 2 ^ 32`.

The fixed point is through `RoundTrip.compileCore`, via `RoundTrip.pipeline`. It is not a
statement about `Pipeline.compile`. The caller supplies **no fuel hypothesis**: the proof
unfolds the lowering dispatcher's internal cap. The premises are genuine production
requirements:
* `n ≠ "run"`: validation inside decompile requires distinct export names, and lowering's
  module check rejects a duplicate export;
* `L + 14 < 2 ^ 32`, for the name's UTF-8 size `L`, is a **sufficient** condition for encoder
  success, used only there. The exact requirement is `L < 2 ^ 32` and
  `L + |encU L| + 9 < 2 ^ 32`, since the encoder writes `L` and the export section's byte length
  as `u32`s. The stated bound implies both through `encU_length_le_five` (`|encU L| ≤ 5`).
  Necessity is not proved.

**Domain restriction.** The global's export comes first. Production decompile rejects the
order `["run" ↦ func 0, n ↦ global 0]`, and that order is not covered.

The name is symbolic throughout. It is rendered by `Render.stringLit` on its UTF-8 bytes, as
`#[export = "…"]` on the `const g_0` field, and lexed as a single `STRING` token of any length.
The stages are:
* `Param/GlobalConstExp/Thms`: decompile, encoder success, render, parse and the located
  source prefix;
* `LexInt/GConstExp/Thms`: production `lex` of the rendered text;
* `Param/GlobalConstExpLower/Thms`: `lowerModule`, `resolveToCore` and `compileCore`;
* `Param/GlobalConstExpRoundTrip/Thms`: the compositions above. `Tests` checks the statements,
  the `none` case, and the name `"g\"é"` (a quote and a non-ASCII character).

### The `i64` constant global with an optional export (`GlobalConstI64Exp*`)

`gConstI64Exp b exp` is `gConstI64 b`, with the export list replaced by
`(exp.map (· ↦ global 0)).toList ++ ["run" ↦ func 0]`. For `exp = none` it is `gConstI64 b`
(`gConstI64Exp_none`, by `rfl`). For every `b : BitVec 64` (both signs, `-2⁶³` and `2⁶³ - 1`
included) and every `exp`:
* `gConstI64Exp_pipeline (hexp : exp ≠ some "run")`: production
  `RoundTrip.pipeline (gConstI64Exp b exp) = .ok (gConstI64Exp b exp)`. The `none` case is
  the merged `gConstI64_pipeline`;
* `bytesClosed_gConstI64Exp` (`bytesClosed_of_pipeline` on that fixed point) and
  `gConstI64Exp_bytesClosed_encoded`, in the shape of `gConstI32Exp_bytesClosed_encoded`. The
  latter also takes the **exact** encoder condition
  `hsz : ∀ n, exp = some n → n.utf8ByteSize < 2 ^ 32 ∧ n.utf8ByteSize + (encU n.utf8ByteSize).length + 9 < 2 ^ 32`;
* `gConstI64Exp_encode_ok_iff`: the production encoder succeeds **iff** that condition holds.

The fixed point is through `RoundTrip.compileCore`, via `RoundTrip.pipeline`. It is not a
statement about `Pipeline.compile`. The caller supplies **no fuel hypothesis**: the proofs
unfold the elaboration and lowering dispatchers' internal caps. The premises are genuine
production requirements:
* `n ≠ "run"`: validation inside decompile requires distinct export names, and lowering's
  module check rejects a duplicate export. The pipeline and `BytesClosed` need nothing else;
* `L < 2 ^ 32 ∧ L + |encU L| + 9 < 2 ^ 32`, for the name's UTF-8 size `L`, is **exact** for
  encoder success and used only there: the export vector has `L + |encU L| + 9` bytes
  (`gConstI64Exp_exportVecBytes_length`), and the encoder writes `L` and that length as `u32`s.
  Sufficiency feeds the merged `EncodeExportsThms` lemmas (`encVec_encExport_eq_ok`,
  `encSection_eq_ok`) to the global-section envelope; necessity is
  `exports_of_encodeModuleWith`. Unlike the `i32` lane's sufficient `L + 14 < 2 ^ 32`, nothing
  is lost.

**Domain restriction.** The global's export comes first. Production decompile rejects the
order `["run" ↦ func 0, n ↦ global 0]`, and that order is not covered.

The delta from the `i32` lane is the `i64` literal: a magnitude above `0xFFFFFFFF` is a
`.largeInt` literal, and the `i64` lane's elaboration, `Check.constant` and lowering lemmas are
reused unchanged. The delta from the unexported `i64` lane is the export attribute, handled by
the `i32` lane's attribute lemmas. The stages are:
* `Param/GlobalConstI64Exp/Thms`: decompile, the exact encoder condition, render, parse and the
  located source prefix;
* `LexInt/GConstI64Exp/Thms`: production `lex` of the rendered text;
* `Param/GlobalConstI64ExpLower/Thms`: `lowerModule`, `resolveToCore` and `compileCore`;
* `Param/GlobalConstI64ExpRoundTrip/Thms`: the compositions above. `Tests` checks the
  statements, the `none` case, the name `"g\"é"` (a quote and a non-ASCII character), and the
  fixed point and `BytesClosed` at `-2⁶³` and `2⁶³ - 1`.

### Export order and the production export-section encoder (`ExportOrder`, `EncodeExports`)

**What `decompile` accepts (`Decompile/ExportOrder`).** Production `Convert.decompile` writes each
export as an attribute of its field, so the recompiled export section lists exports field by
field (`Convert.loweredExports`). Before converting, `decompile` checks that the module's export
section already has that order and otherwise fails with `"export order not reproducible by field
order"`. `ExportsInFieldOrder m` is that check, with production's `nfi`/`ngi`.
`fieldTargets m` lists the import targets (in import order), then one zero-based memory target per
defined memory, then the defined globals, then the defined functions. The memory targets do not
apply the offset of memory imports: they are the defined memories' indices only in the supported
domain without memory imports, and outside it membership need not identify an actual defined
memory.

The proved statements are:
* **Necessity (implication).** `exportsInFieldOrder_of_decompile`: `decompile m = .ok d` implies
  `ExportsInFieldOrder m`. So `decompile_ne_ok_of_not_inFieldOrder` rejects every module that fails
  the check.
* **Exact form (iff, no premise).** `exportsInFieldOrder_iff` and `exportsInFieldOrder_iff_blocks`:
  the check holds iff `loweredExports` returns the export section itself, that is, iff the section
  equals its grouping by target in `fieldTargets` order. The `(name, index)` comparison loses
  nothing, because an export is exactly that pair.
* **Sortedness (iff, given `(fieldTargets m).Nodup`).** `exportsInFieldOrder_iff_sorted`: the
  check holds iff every export targets an element of `fieldTargets m` and the exports are sorted
  by the target's position, nondecreasing (`List.Pairwise` on `targetRank`). Preserved exactly:
  exports grouped by target in import, memory, global, then function order, and each target's exports in
  their original relative order. Names do not matter.
* **Up to reordering (iff, given `(fieldTargets m).Nodup`).** `loweredExports_perm_iff`:
  `loweredExports` is a `List.Perm` of the export section iff every export targets an element of
  `fieldTargets m`. Table and tag exports, function and global indices beyond the imported and
  defined ones, and memory indices at least `m.memories.length`, are dropped by `loweredExports`,
  so the hypothesis excludes them.
  `withFieldOrderExports m` (the section replaced by `loweredExports`) passes the check
  (`withFieldOrderExports_inFieldOrder`), and its section is a permutation of `m`'s.
  `withFieldOrderExports_eq_self_iff` shows it equals `m` exactly when `m` passes.

* **When the `Nodup` hypothesis holds (iff, no premise).** `fieldTargets_nodup_iff`:
  `(fieldTargets m).Nodup` iff `nfi m + m.funcs.length ≤ 2^32`,
  `ngi m + m.globals.length ≤ 2^32` and `m.memories.length ≤ 2^32`. Up to reordering,
  `fieldTargets m` is the function targets `idx 0, …, idx (nfi m + m.funcs.length - 1)`, the
  global targets `idx 0, …, idx (ngi m + m.globals.length - 1)` and the memory targets
  `idx 0, …, idx (m.memories.length - 1)` (`fieldTargets_perm`). The memory block is numbered
  from `0` because `decompile` rejects mixing imported and defined memories. It models that supported domain, not the
  memory index space of a module with memory imports: it does not apply the offset `k` of `k`
  memory imports, and there membership need not identify an actual defined memory. `nfi` and `ngi` count
  exactly the imports the fold numbers as functions and globals, and `Convert.idx` reduces modulo
  `2^32`, so a larger index space repeats a target. The corollaries
  `exportsInFieldOrder_iff_sorted_of_bounds`, `loweredExports_perm_iff_of_bounds`,
  `withFieldOrderExports_inFieldOrder_of_bounds` and `withFieldOrderExports_perm_of_bounds` take
  these three bounds in place of `(fieldTargets m).Nodup`.

The bounds are not derived from validation or decompile success. `Validation.ModuleOk` checks
each import, function and global separately and has no premise on their number, and `decompile`
adds no count check, so no `Nodup` statement for every decompilable module is made.

**Scope.** When the check fails, the reordered module is a **different Core module**
(`withFieldOrderExports_eq_self_iff`). Different encoder bytes are established only for the
concrete `b = 7` example below, not in general. No semantic or observational equivalence with
the original is claimed; export order is observable, for example in a JS exports object.
Passing the export check is necessary but not sufficient for `decompile`: input validation, the
imported-start check, the memory/table/data/element/tag check and per-instruction conversion
still apply. The exact representation results (Core fixed points, `BytesClosed`) stay limited
to modules already in field order. `ExportOrder.Tests` checks this on two modules. Both are
`gConstI32 b` with two exports:
* `[g ↦ global 0, run ↦ func 0]`, which is #9889's `gConstI32Exp b (some "g")`, passes, and
  `decompile` accepts it at `b = 7`;
* `[run, g]` is rejected for every `b`, with production's exact error;
* its reordering is the first module, and the two encode to different bytes at `b = 7`.

**The production export-section encoder (`Binaryen/Exe/EncodeExports`).** These are generic
facts about `Binaryen.Exe` (`encU32`, `encName`, `encExport`, `encVec`, `encSection`). They are
stated as iff with the exact output. The closed forms `nameBytes`, `exportBytes`,
`exportVecBytes` and `exportSectionBytes` are in `EncodeExportsDefs`.
* `encU32 n` succeeds iff `n < 2^32` (output `encU n`).
* `encName s` succeeds iff `s.utf8ByteSize < 2^32`.
* `encExport e` succeeds iff the name fits. The index never fails, because `Idx` is below `2^32`
  by type and `encIdx` is total.
* `encList`/`encVec encExport es` succeeds iff every name fits (and, for `encVec`,
  `es.length < 2^32`).
* `encSection n c body` succeeds iff `c = 0` (output `[]`) or `body.length < 2^32`.
* The export section as `encodeModuleWith?` builds it (`encVec encExport es >>= encSection 7
  es.length`) succeeds iff every name fits and `(exportVecBytes es).length < 2^32`
  (`exportSection_eq_ok`). The count bound follows from that.
* Lengths: `exportBytes_length` is `|encU L| + L + 1 + |encU idx|` for a name of UTF-8 size `L`.
  `exportVecBytes_length` is `|encU count|` plus the sum of the entry lengths. One shared
  `encU_length_le_five` and `encU_length_pos` bound a `u32`'s LEB128 between 1 and 5 bytes.

For the whole module only **necessity** is proved. If `encodeModuleWith? dc m` succeeds, every
export name fits, the export vector's length is below `2^32`, and `exportSectionBytes m.exports`
is an infix of the output (`exports_of_encodeModuleWith`). Module success also depends on every
other section, so no module-level iff is stated. The per-family copies of these facts
(`encU_length_le_five` in four proof modules, `exportSection` in the `XTree`/`KTrees` encoder
proofs) are left unchanged. `EncodeExportsTests` re-derives `gConstI32`'s one-export section
`[7, 7, 1, 3, 'r', 'u', 'n', 0, 0]`. It also gives the two-export section
`[n ↦ global 0, "run" ↦ func 0]` for a symbolic name: it succeeds iff `L + |encU L| + 9 < 2^32`,
with an `L + |encU L| + 9`-byte vector. `Binaryen` does not import `Wax`, so these examples
restate the exports instead of importing the Wax modules.

### Explicit export-order normalization (`ExportNormalize`, `GlobalConstExpNormalize`)

**What it is.** A proof-only topic on top of `ExportOrder`. It does not change production
`Convert`, and nothing reorders exports silently: production `RoundTrip.pipeline` still fails on
every module not in field order (`pipeline_ne_ok_of_not_inFieldOrder`, via
`exportsInFieldOrder_of_pipeline`). Normalization is the caller's explicit choice to run the
pipeline on `withFieldOrderExports m`. `NormalizedRoundTrip m` says the pipeline (decompile,
render, parse, `RoundTrip.compileCore`; not `Pipeline.compile`) maps that representative to
itself.

**Scope, stated precisely.**
* **Non-export fields** are preserved with no premise: `SameExceptExports (withFieldOrderExports m)
  m` holds by `rfl`, and `eq_iff_sameExceptExports` says two modules are equal iff they agree
  there and on their export lists.
* **Exports** are a permutation of `m`'s (`withFieldOrderExports_perm_of_bounds`), and for each
  target the exports of that target keep their order (`withFieldOrderExports_filter`): only
  exports of different targets are reordered, and names are never sorted. Normalization is
  idempotent.
* **Bounds.** Permutation and stability take `nfi m + m.funcs.length ≤ 2^32`,
  `ngi m + m.globals.length ≤ 2^32`, `m.memories.length ≤ 2^32` (together exactly
  `(fieldTargets m).Nodup`) and every export targeting an imported or defined function or global,
  or a memory index below `m.memories.length` (a defined memory only when there are no memory
  imports). The bounds are representational and not derived from
  validation. No fuel premise appears.
* `NormalizedRoundTrip.spec` packages the output: in field order, equal to `m` except for the
  export section, which is a permutation of `m`'s, and `BytesClosed`.
* Every existing pipeline fixed point is a normalized round trip with identity normalization
  (`normalizedRoundTrip_of_pipeline`); on field-order modules the two notions coincide.

**Not equivalence.** Export order is observable (JS API), and when `m` is not in field order the
output differs from `m` (`normalized_ne_of_not_inFieldOrder`). No semantic or observational
equivalence is claimed.

**Instances (`Param/GlobalConstExpNormalize`).** `gConstI32ExpRev b n` and `gConstI64ExpRev b n`
are the exported constant-global modules with the previously rejected order
`["run" ↦ func 0, n ↦ global 0]`. For every `b` and `n`, production rejects them, and they
normalize to `gConstI32Exp b (some n)` / `gConstI64Exp b (some n)` by `rfl`. For `n ≠ "run"`,
`normalizedRoundTrip_gConstI32ExpRev` / `…I64ExpRev` hold: success comes from the landed fixed
points `gConstI32Exp_pipeline` / `gConstI64Exp_pipeline`, not from an assumed pipeline result.
The `_normalized_spec` corollaries add the swap permutation, the non-export fields and
`BytesClosed`. The tests give positive bytes for the normalized `i32` module at `b = 7`,
`n = "g"` from `gConstI32Exp_bytesClosed_encoded`, the `i64` instance with the name `"g\"é"`,
and (`ExportNormalize.Tests`) stability on three exports, two of them of one global.

### Export-index premises for decoded modules (`ExportBounds`)

`ExportOrder` and `ExportNormalize` take two premises on a module: **capacity**
(`nfi m + m.funcs.length ≤ 2^32`, `ngi m + m.globals.length ≤ 2^32` and
`m.memories.length ≤ 2^32`, exactly `(fieldTargets m).Nodup`) and **targets** (every export targets an element of
`fieldTargets m`). `Decompile/ExportBounds` discharges them for decoded modules, keeping decoding
and validation apart. It is a client of the public `decodeModule_sound`/`Encodes` grammar and of
`Validation.ModuleOk`, and changes neither.

* **Decoding alone gives capacity** (`decode_bounds`, `fieldTargets_nodup_of_decode`), with no
  size, validation or fuel premise. Every section's byte length is a `u32` (`Section`), and each
  import, global and code entry takes at least two bytes, so imports, globals and function bodies
  each number below `2^31`. Each memory entry takes at least one byte, so memories number below
  `2^32`.
* **Decoding does not give targets.** `readExport` reads indices of all five kinds with no range
  check. `ExportBounds.Tests` decodes a module exporting `func 5` with one function: capacity
  holds, the export is not a field target, and the module is invalid.
* **Validation gives target ranges** (`exportTargets_of_valid`): `ExportOk` places a function
  export below `nfi m + m.funcs.length`, a global export below `ngi m + m.globals.length` and a
  memory export below `nmi m + m.memories.length`. For a valid module without memory imports
  (`nmi m = 0`), the target premise holds **exactly** when every export is a function, global or
  memory export (`exportTargets_iff_of_valid`, `FieldKindExports`). There are two additional
  premises, and neither can be dropped:
  - the kind condition: `ExportBounds.Tests` decodes a **valid** module with a table export, for
    which the target premise fails and normalization would drop the export;
  - `nmi m = 0`: a valid module exporting an **imported** memory fails the target premise
    although its export is of a field kind.

  A valid module exporting a defined memory satisfies both and normalizes with its export kept.
* **Composition** (`normalize_of_decode`, `NormalizedRoundTrip.spec_of_decode`): for a decoded,
  valid module without memory imports whose exports are all function, global or memory exports,
  the permutation, stability, idempotence and field-order results hold with no other premise.
  `spec_of_decode` still assumes `NormalizedRoundTrip m`. Normalization itself is unchanged, and exact
  export order is still not preserved.

## Input stage

`Input.ofModule` and `Input.ofBytes` define what the decompiler accepts. Their errors are separate:

- **`undecodable d`.** The repository's Core 3.0 decoder (`Binary.Core.Decode.decodeModule`) rejected
  the bytes. That decoder is sound and complete for the Core 3.0 binary grammar, apart from
  one limit: at most `Decode.maxLocals` (50000) locals per function (`Binary.Core.decode?_eq_none_iff`).
  So the bytes encode no Core 3.0 module within that limit: they are malformed, use a
  proposal outside Core 3.0, or exceed the locals limit (`ofBytes_undecodable_malformed`).
  `ofBytes` accepts exactly the bytes that encode a valid module within the limit (`ofBytes_ok_iff`).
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
