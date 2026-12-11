# Wax Core Fragment

The **Wax Core Fragment** is a named subset of Wax `v0.3.0`; it is not the full language.
It lives in the `Silmaril.Wasm.Wax` namespace (modules `Silmaril.Wasm.Wax.{Syntax,Lex,Parse,
Desugar,Elab,Compile,Fold,Equiv}` and `Silmaril.Proofs.Wasm.Wax.*`). Full-language work
belongs under `Silmaril.Wasm.Wax.Full`. Once the full syntax lands, a checked inclusion
`Wax Core Fragment → Wax.Full` (AST embedding, commuting with parsing and lowering) relates
the two. That inclusion is not yet present.

[Wax](https://ocsigen.org/wax/) is a Rust-like syntax for WebAssembly by Jérôme Vouillon,
announced in [Wax: A User-Friendly Syntax for WebAssembly](https://tarides.com/blog/2026-11-26-wax/)
(Tarides, 26 November 2026). The announcement links the implementation,
[ocsigen/wax](https://github.com/ocsigen/wax) (Apache-2.0), and its
[documentation](https://ocsigen.org/wax/). This development formalizes a fragment of
Wax in Lean, as executable code, and connects it to the repository's Core 3.0 binary
and text formats.

## Sources and pins

| Source | Pin |
| --- | --- |
| Announcement | <https://tarides.com/blog/2026-11-26-wax/> ("Wax is still young, at release 0.3") |
| Reference implementation | [ocsigen/wax `v0.3.0`](https://github.com/ocsigen/wax/tree/v0.3.0), commit `a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047` |
| Grammar | `src/lib-wax/lexer.ml`, `src/lib-wax/parser.mly`, `src/lib-wax/ast.mli` at that commit |
| Lowering | `src/lib-wax/ast_utils.ml` (`lower_while`), `src/lib-conversion/to_wasm.ml` |
| Language guide | `docs/src/language.md`, `docs/src/correspondence/*.md` at that commit (published at <https://ocsigen.org/wax/>) |
| Reference binary | release asset `wax-linux-x86_64` of `v0.3.0`, checked against the release's `SHA256SUMS` |
| Independent tool | [`wasm-tools`](https://github.com/bytecodealliance/wasm-tools) (validation, text-to-binary) |

## What is formalized

| Layer | Module | Contents |
| --- | --- | --- |
| AST | `Silmaril.Wasm.Wax.Syntax.Defs` | `ast.mli`'s `instr_desc` and `modulefield` restricted to the fragment below, same constructor names |
| Lexer | `Silmaril.Wasm.Wax.Lex.Defs` | `lexer.ml` as longest match with sedlex tie-breaking; strict UTF-8 byte decoding (`decodeUtf8`) |
| Parser | `Silmaril.Wasm.Wax.Parse.Defs` | `parser.mly` as precedence climbing with its `%left/%right/%nonassoc` table; `parseString`, `parseBytes` |
| Sugar | `Silmaril.Wasm.Wax.Desugar.Defs` | `lowerWhile` (upstream `lower_while`), compound assignment, the normalizer `desugar` |
| Lowering | `Silmaril.Wasm.Wax.Elab.Defs` | type-directed elaboration to `Silmaril.Wasm.Module`; `lower = lowerCore ∘ desugarModule` |
| Outputs | `Silmaril.Wasm.Wax.Compile.Defs` | `lowerValid` (lowering gated by the sound validator `Validation.validate?`), `toWasm` (certified encoder `Binaryen.Exe.encodeModule?`), `toWat` (`Tools.Print.printModule`, read back by the certified text parser), and their compositions with both parsers |
| Driver | `tools/wax/WaxLean.lean` | `wax-lean INPUT.wax [-f wasm\|wat\|ast] [-o OUTPUT]` |
| Equivalence | `Silmaril.Wasm.Wax.Equiv.Defs`/`Thms` | sugar equivalence (`Step`, `SugarEq`, `ModuleSugarEq`) and its theorems |
| Folding | `Silmaril.Wasm.Wax.Fold.Defs`/`Thms` | folded forests versus flat instruction sequences, `wasmArity` for Core instructions |
| Output theorems | `Silmaril.Wasm.Wax.Compile.Thms` | parser agreement, binary and text soundness, commutation |
| Tests | `Silmaril.Wasm.Wax.Tests`, `tests/wax/` | golden binaries from the reference compiler; accepted and rejected inputs; equivalence examples; differential script |

## Theorems

All are kernel-checked with only `propext`, `Classical.choice` and `Quot.sound`.

| Statement | Meaning |
| --- | --- |
| `decodeUtf8_ok_iff`, `parseBytes_ok_iff`, `parseBytes_toUTF8`, `parseBytes_invalid`, `compileBytes_toUTF8`, `watOfBytes_toUTF8` | the byte parser is the string parser behind strict UTF-8: it accepts exactly UTF-8 images, and agrees with the string parser on them |
| `toWasm_valid`, `toWasm_sound` | the binary encodes the lowered module in the SpecTec-transcribed binary grammar, and that module is valid (`Validation.ModuleValid`) |
| `toWasm_eq_iff` | two binaries are equal exactly when the lowered modules are (the binary map is injective on lowered modules) |
| `toWat_sound`, `toWat_unique` | the WAT text (annotations removed) encodes the lowered module in the Core 3.0 text grammar, and no other module |
| `toWat_toWasm` | the text and the binary encode the same module (the two outputs commute) |
| `toWat_reparse` | re-assembling the text with the repository's `wasm-tools parse` gives a binary of the lowered module |
| `Fold.flattenForest_injective`, `Fold.decode_flattenForest` | for any arity, postfix flattening is injective on well-formed folded forests, with `decode` as inverse |
| `Fold.image_iff`, `Fold.decode_isSome_iff`, `Fold.flatten_decode` | the image of flattening is exactly the sequences passing the stack-height check `Stackable`, on which `decode` is a right inverse |
| `Fold.moduleStackable_sound` | a module passing `moduleStackable` has every body equal to the flattening of a well-formed forest of Core instructions |
| `sugarEq_iff`, `moduleSugarEq_iff`, `sugarEq_desugar`, `desugar_idem` | sugar equivalence holds exactly between programs with the same `desugar` normal form; every program is equivalent to its normal form, which is a fixed point |
| `lower_of_moduleSugarEq` | sugar-equivalent modules lower to the same Core module |

### The three equivalences

* **Syntactic (sugar) equivalence**, `SugarEq`/`ModuleSugarEq`: the equivalence closure of
  three documented identifications, applied at any position: `while` (upstream
  `lower_while`), compound assignment, and an empty block type `()` read as an omitted one
  (`parser.mly`, `blocktype`). It is defined without reference
  to the lowering, and the lowering respects it.
* **Lowering equivalence**: equality of lowered modules, equivalently of binaries
  (`toWasm_eq_iff`). It is strictly coarser than sugar equivalence. The tests exhibit
  programs with equal binaries that are not sugar-equivalent: renamed locals, literal
  spellings (`16`/`0x10`), inferred versus written annotations, and unexported function
  names. **The lowering is therefore not injective up to sugar equivalence**, and this
  development does not claim it.
* **Observational equivalence** (same behaviour when run): not formalized here. Wax's
  default decompiler mode is checked by upstream on behaviour; this development has no
  decompiler.

Injectivity is proved where it holds: from the folded structure to the instruction stream
(`Fold`), and from lowered modules to binaries (`toWasm_eq_iff`).

## Literal-encoding agreement with full Wax

`Silmaril.Wasm.Wax.Full.Fragment.Literal.Thms` relates the fragment's and the full
compiler's encodings of one numeric literal at one scalar type. It is complementary to the
expression-layer commutation `Fragment.LowerScalar` and covers that layer's "literals"
obligation. Inputs are related by the text format's value relations, and neither compiled
output is assumed:

* `int_agrees`: for `Text.UN N s n`, both emit `intConst (ofNat n)`;
* `neg_int_agrees`: for `-s`, both fold exactly when `n ≤ 2^(N-1)`
  (`negFits_iff`), and otherwise both emit `0 - n`;
* `float_agrees`: for `Text.FN t x b`, both emit `floatConst b` when the full fast reader
  accepts `x`;
* `Literal.Tests`: fixtures for the width and sign boundaries at `i32`/`i64`, and for
  floats.

The module documentation lists what is excluded: typing, integers out of range at the
type, floats outside the fast reader or read only by the reference, and character, string
and `v128` literals.

## The legacy-parser law on a canonical token profile

`Silmaril.Wasm.Wax.Full.Fragment.ParseProfile.Thms` addresses the legacy-parser law
(`ParserAgreesOn`, stated but not proved universally in
`docs/projects/wasm/wasm-wax-fragment-inclusion.md`) on an explicit shared syntax profile. The
profile is canonically spaced token lists of:
* the 113 keyword and punctuation spellings, which the two lexers share exactly;
* ASCII identifiers that are not keywords.

Two consecutive quote tokens are excluded, because `' '` is a character literal.

* **Lexing, proved for both independent lexers** (`frag_lex`, `full_lex`, `lex_translate`).
  This covers the full lexer's own strict UTF-8 decoder and its longest-match automaton
  over every rule of `lexer.ml`. The full token stream is the fragment stream under the
  token translation `translate`.
* **Reduction, proved** (`parserAgreesOn_iff`): on the profile, `ParserAgreesOn (spell ts)`
  is equivalent to the token-level grammar obligation `TokenGrammarAgrees`.
* **Grammar, not proved.** `parserAgreesOn_of_grammar` takes it as a hypothesis. The
  fixtures run `checkParserAgrees` only as an oracle.
* **Excluded:** numeric, character and string literals; comments; other whitespace;
  non-ASCII text.
* **Mismatches:** none found on the profile.

### Parser agreement, proved on function signatures

`Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Thms` proves the legacy-parser law outright,
not conditionally, on an independently defined grammar subset: modules of function
signatures with scalar named parameters, at most one scalar result, and empty bodies.
* `fragment_parse`: the legacy fragment parser returns exactly `fs.map SigFun.wax`.
* `full_parse`: the full parser returns a module that retracts to the same module.
* `parserAgreesOn_sigs`: hence the law holds on these sources.

Both parsers are executed symbolically on the token streams that the lexing theorems
characterize. Statements, operators, locals and literals inside bodies are the next
grammar steps.

## Gaps

* The elaborator is executable and differential-tested, not proved. Its outputs are
  proved valid through the validation gate, but its agreement with the reference is
  tested only. Two properties are
  tested on the corpus but not proved for all programs: that every lowered body is
  tree-shaped (`moduleStackable`), and that lowering agrees with the reference compiler.
* The lexer and parser are tested, not proved against a grammar; there is no Wax printer
  and no parse/print round trip.
* Decompilation (Wasm/WAT to Wax), the formatter, trivia, source maps and the constructs
  listed as unsupported above are not formalized.

### Coverage map (against `ast.mli` of `v0.3.0`)

| Upstream construct | Status |
| --- | --- |
| Literals: integers (decimal, hex, `_`), floats (decimal, hex, `inf`, `nan`, `nan:0x…`), characters with all escapes | parsed and lowered; flexible literal typing as in the language guide |
| Strings `"…"`, `t # "…"` | parsed (bytes, `\xNN` may be non-UTF-8); lowering only as export/import names |
| Unary `- + !`, all binary operators, compound assignment, `?:` | parsed and lowered |
| `let` (single, annotated, multi-value, `_`), `=`, `:=`, `_ = e` | parsed and lowered |
| `as` (numeric conversions, `_s`/`_u`/`_strict`, reference casts, `&i31` boxing, `i31`/packed reads), `is`, `!` (non-null), `(e : t)` | parsed and lowered |
| Struct and array types, literals (`{t\| …}`, `{..}`, `[t\| …]`, `[v; n]`, `[..; n]`), field and element access, `.length()` | parsed and lowered |
| Numeric methods (`abs`, `sqrt`, `clz`, `rotl`, `min`, `to_bits`, …) | lowered |
| `do`, `loop`, `if`/`else`, `while` (with continue-expression), labels, `br`, `br_if`, `br_table`, `br_on_null`, `br_on_non_null`, `br_on_cast(_fail)`, `return`, `become`, `nop`, `unreachable` | parsed and lowered (no block parameters or multi-value block types) |
| Functions, globals (`const`/`let`), imports (functions, globals; grouped and single), `#[export]`, `#[export = "…"]`, `#[import = "…"]`, `#[start]`, type aliases, `rec` groups, supertypes, `open` | parsed and lowered |
| Holes `_`, `Sequence` as an operand, calls through references (`call_ref`) | parsed; not lowered |
| Memories, data, tables, element segments, tags, exceptions (`try`, `throw`), stack switching, SIMD, wide arithmetic `i64::…`, atomics | rejected as unsupported |
| `dispatch`, `match`, descriptors, exact types `&!t`, branch and compilation hints, conditional compilation, `#![module]`/`#![feature]` | rejected as unsupported |
| Non-ASCII identifiers (`XID_Start`/`XID_Continue`) | rejected (documented divergence) |
| Comments and layout (trivia), source maps, formatter, lints, LSP | not modelled |
| Decompilation (Wasm/WAT to Wax) | not implemented |

The lowering reproduces the reference compiler's index assignment, type reuse and
instruction selection on this fragment (see the module documentation of
`Silmaril.Wasm.Wax.Elab.Defs`). The elaborator is not a complete Wax type checker. Its
output goes through the sound validator `Validation.validate?`, so a type error it misses
is still a rejection ("type error: the lowered module does not validate") and never an
invalid binary. The message differs from the reference's.

## Stable API

The fragment's stable entry points are:

* syntax: `Wax.Module`, `Wax.Field`, `Wax.Instr`;
* parsers: `Wax.parseString`, `Wax.parseBytes`, `Wax.decodeUtf8`;
* lowering: `Wax.lower`, `Wax.lowerCore`, `Wax.desugar`, `Wax.desugarModule`;
* outputs: `Wax.toWasm`, `Wax.toWat`, `Wax.compileString`, `Wax.compileBytes`,
  `Wax.watOfString`, `Wax.watOfBytes`;
* relations: `Wax.SugarEq`, `Wax.ModuleSugarEq`, and the `Wax.Fold` development.

Full-language modules should not `open Silmaril.Wasm.Wax` unqualified, because these short
names (`Instr`, `Module`, `lower`) belong to the fragment.

## Checks

```sh
lake build Silmaril.Wasm.Wax.Tests wax-lean
python3 -I tests/wax/differential.py .lake/build/bin/wax-lean path/to/wax-linux-x86_64 path/to/wasm-tools
```

The conformance corpus `tests/wax-full` (410 cases recorded from the reference) is run with
the expected-failure profile `tests/wax/wax-full.xfail.txt`:

```sh
python3 -I tests/wax-full/harness.py candidate --compiler .lake/build/bin/wax-lean --wat \
  --unsupported 'unsupported|^usage: wax-lean' --xfail tests/wax/wax-full.xfail.txt
```

`make check` runs this command whenever `wax-lean` is among the check targets, which
includes any change under `Silmaril/Wasm/Wax`. An expected failure that starts passing
(XPASS), or any new failure, fails the check.

Result: `pass=431 xfail=5 fail=0 xpass=0`, with 234 cases counted as unsupported. The 5
expected failures are four float literals that the reference accepts against WAT's rules
and the non-ASCII identifier divergence.

The differential script compares, for every `tests/wax/valid/*.wax`, the `wax-lean`
binary with the reference binary minus its custom sections (byte for byte), validates
it with `wasm-tools validate`, and re-assembles the `wax-lean` WAT with `wasm-tools parse`
(byte for byte); every `tests/wax/invalid/*.wax` must be rejected by both compilers.
