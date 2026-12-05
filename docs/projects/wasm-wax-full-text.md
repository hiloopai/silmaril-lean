# Wax full lowering: text layer (tracks T3 and T4)

This is the text side of the full Wax 0.3.0 lowering described in
[wasm-wax-full-lowering.md](wasm-wax-full-lowering.md). It turns the target syntax of track T1
(`Full.Compile.Target`) into WAT, and resolves its text instance into the binary instance that
T1's encoder writes. The reference is [ocsigen/wax](https://github.com/ocsigen/wax) at commit
`a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047` (release `v0.3.0`), introduced in
[Wax: A User-Friendly Syntax for WebAssembly](https://tarides.com/blog/2026-11-26-wax/).

The modules depend only on T1's `Target` and `Binary.Encode` headers and on
`Silmaril.Wasm.Tools.Wast.Json` (literal readers). They do not use the full source AST, the
grammar track, the module shape of T2, or the Wax renderer, and they define no second target
syntax.

## Modules

| Module | Contents | Upstream |
| --- | --- | --- |
| `Full.Compile.Text.Spelling.Defs` | `Spelling.text`, the text instance of T1's `Spelling`: `TIdx` (numeric or `$id`), labels, `TypeUse` (index and/or inline signature), aliases by name, constants as literal text, `V128Lit` | `ast.mli` `Text` |
| `Full.Compile.Text.Escape.{Defs,Thms}` | String-literal escaping (readable UTF-8 or all-`\hh` binary), `idchar`, `$id` / `$"…"` spelling, and readers for both | `unicode.ml` `escape_string`, `lexer.ml` `is_valid_identifier`, `output.ml` `id_string` |
| `Full.Compile.Text.Resolve.Defs` | Name and label resolution, alias expansion, block-type normalization, type-use resolution with implicit types, literal reading, `TInstr → BInstr` | `text_to_binary.ml`, `parser.mly` `block_type` |
| `Full.Compile.Wat.Mnemonic.{Defs,Thms}` | Mnemonic and natural-alignment tables for every operator family | `output.ml`, `simd.ml` `wat_mnemonic` |
| `Full.Compile.Wat.Render.Defs` | Types, type uses, block types, limits, hint annotations, `(@feature …)`, `(@type …)`, and flat instruction sequences with upstream's line filling | `output.ml`, `printer.ml` |
| `Full.Compile.Wat.Tests` | Golden tests against the reference compiler, described below | — |

## What is proved, what is tested, what is neither

There are three separate claims, with separate evidence.

1. **Compiler output.** The renderer prints what upstream prints. This is checked by golden
   tests (`#guard`), not proved. For the 15 functions of two fixtures, the rendering equals
   `wax -i wat -f wat --unfold` byte for byte (`families.wat`'s `$id` shares `$callee`'s body). The fixtures cover every T1 feature family,
   type-index and inline block types, all hint kinds, quoted identifiers, memory and table
   operands, literals, and line filling at the 78-column margin. Resolving the same ASTs and
   encoding them with T1's encoder gives the reference compiler's function bytes and hint
   offsets. That includes the implicit type indices, when the type uses are threaded in
   upstream's order.
2. **Text image.** Rendered strings and identifiers read back to what was rendered. This is
   proved in `Text.Escape.Thms`:
   - `readStringBody_escapeChars`: a rendered string body followed by its quote reads back as
     the original bytes, and reading resumes right after the quote. This holds both for
     readable text and for non-text bytes.
   - `readId_idSpelling`: a rendered `$id` reads back as the identifier and stops where it
     ends.

   The readers are this module's own grammar, not a WAT lexer: they do not accept `\u{…}`,
   which the renderer never writes. Each mnemonic table is defined exactly where the encoder
   has an opcode (`Wat.Mnemonic.Thms`, `*_isSome`). So the renderer prints only instructions
   that exist, and rejects the others.
3. **Reader soundness.** Neither the instruction renderer nor the resolver is proved to be
   inverted by any WAT reader. As external evidence, `golden.py` has `wasm-tools parse` read
   the reference rendering and compares the resulting function bytes. They agree for every
   function except `families.wat`'s `switching`, whose implicit block type the two tools
   number differently (see below).

   `(@type $a)` alias uses and `(@feature …)` are Wax extensions of WAT that standard readers
   reject. `golden.py` therefore reads the `--desugar`ed rendering, and it reports per
   function whether that rendering is identical to the plain one (`standard yes`).

Constants are read with the WebAssembly text format's literal relations, through
`Tools.Wast.Json.intLit?`, `natLit?` and `floatLitFast?`. These are sound for `Text.IN`,
`Text.UN` and `Text.FN` (`Tools.Wast.Json.Thms`). This is the repository's existing
supported path for literals; upstream uses its own number parser instead.

## Differences from upstream

- **Errors instead of crashes.** Upstream raises an exception for an unknown identifier,
  label, field or alias, and for a type use with neither an index nor a signature. Here
  these are errors. Rendering an operator that has no opcode is also an error; upstream
  either prints it or crashes.
- **Stricter resolution.**
  - A name bound twice in one index space is an error; upstream takes the last binding.
  - An inline signature after `(type x)` must match type `x`, as the text format requires;
    upstream ignores the signature.
  - A cyclic alias is an error.
- **Shared syntax.** T1's `Instr` has no `Folded`, `String`, `Char` or `If_annotation`
  nodes. So the renderer prints the flat (`--unfold`) layout only. `@string`, `@char` and
  `@if` are not handled here.
- **`i8x16.shuffle` lanes.** In the text instance these are a `V128Lit` of shape `i8x16`,
  because T1's constructor carries an `R.V128`.
- **Line filling.** The renderer reproduces the filling between an instruction's items, and
  the all-or-nothing break of a parenthesised group wider than the line. It does not break
  inside a group nested in another group.

## Integration prerequisites

- **T1 (#7691) must merge first.** This branch is stacked on it and will be retargeted to
  `main` once T1 merges.
- **T2 (module shape) supplies the `Env` index spaces and drives the type uses.** For each
  function body the caller passes the spaces of upstream's pass 1: types, functions,
  tables, memories, globals, tags, data and element segments, locals including parameters,
  struct field names, aliases, and explicit function types. The caller also threads one
  `TypeUses` state through the module and places `TypeUses.added` after the explicit types.
- **Upstream's implicit-type order is not the text format's.** Upstream numbers implicit
  types in this order: imports, function declarations, function bodies, table
  initializers, globals, element segments, data segments, then tags. `wasm-tools` numbers
  them in textual order. To reproduce upstream's bytes, T2 must thread `TypeUses` in
  upstream's order. The tests do so.
- **Operand order of `memory.init` and `table.init`.** The text instance keeps WAT's order,
  `(memory, data)` and `(table, elem)`. The resolver swaps them into the binary order that
  T1's encoder writes, as upstream does. T1's constructor names, `memoryInit (mem data)` and
  `tableInit (t e)`, describe only the text order.
- **Module fields** (functions with locals and `compilation_priority`, data, elem, tags,
  imports, exports) are printed by the module shape's printer. It can use the helpers here:
  - `priorityHint`, `featureAnnotation`, `typeAliasDef`, `recType`, `subType`, `limits`;
  - `quoteBytes` for data segments.

## Evidence

```sh
# Reference compiler: release asset wax-linux-x86_64 of ocsigen/wax v0.3.0, whose SHA-256
# b30db250acb3f50f38e46177120fe43de22a296fd263f8cef61681987dd7c9ed matches the release's
# SHA256SUMS. wasm-tools 1.262.0 (x86_64-linux archive SHA-256
# 655b8df67d54c3ef9b52fc237c4e94bbfbb5f5f43825245cb0940a7002a9ed65).
python3 -I tests/wax-full/text/golden.py WAX WASM_TOOLS tests/wax-full/text/text.wat \
  mvp,mutable-global,saturating-float-to-int,sign-extension,reference-types,multi-value,bulk-memory,simd,gc,exceptions,memory64,multi-memory,function-references
python3 -I tests/wax-full/text/golden.py WAX WASM_TOOLS tests/wax-full/encode/families.wat \
  mvp,mutable-global,saturating-float-to-int,sign-extension,reference-types,multi-value,bulk-memory,simd,relaxed-simd,gc,exceptions,legacy-exceptions,memory64,multi-memory,function-references,tail-call,threads,stack-switching,wide-arithmetic,custom-descriptors
lake build --wfail Silmaril.Wasm.Wax.Full.Compile.Wat.Tests \
  Silmaril.Wasm.Wax.Full.Compile.Text.Escape.Thms Silmaril.Wasm.Wax.Full.Compile.Wat.Mnemonic.Thms
```

The feature lists are explicit; `all` is rejected by the script. `wasm-tools` 1.243.0 cannot
read `ref.cast_desc_eq`, so the reader check needs 1.262.0. That is also the version
`Tools.Wast` follows.

## Next steps

- The folded layout (`folding.ml`), once the shared syntax or a printer option provides
  operand grouping.
- Module-field rendering on T2's module shape.
- A differential harness over upstream's corpus (T9).
- On the Core 3.0 + SIMD subset, agreement with `Tools.Print.printModule`, the certified
  printer whose output is checked by read-back (T7).
