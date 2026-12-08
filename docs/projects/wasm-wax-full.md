# Wax, full layer: syntax, lexer, parser and preprocessing

This project formalizes the whole front end of **Wax** 0.3.0, the Rust-like WebAssembly syntax
described in [Wax: A User-Friendly Syntax for WebAssembly](https://tarides.com/blog/2026-11-26-wax/)
(Tarides, 2026-11-26). Everything is pinned to
[ocsigen/wax](https://github.com/ocsigen/wax) tag `v0.3.0`, commit
`a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`. Upstream paths below are relative to that commit.

It lives under `Silmaril/Wasm/Wax/Full/` (namespace `Silmaril.Wasm.Wax.Full`). The smaller
fragment in `Silmaril.Wasm.Wax` is a separate development, and this project does not change it.

## Phases and where they live

| Upstream phase | Upstream source | Lean module | Status |
| --- | --- | --- | --- |
| AST | `src/lib-wax/ast.mli`, `Make_types` in `src/lib-wasm/ast.ml`, `cond` in `src/lib-wasm/ast.ml`, `src/lib-wasm/hints.mli` | `Full.Syntax.Defs` | **frozen** (this document) |
| Tokens | `%token`s of `src/lib-wax/parser.mly` | `Full.Token.Defs` | **frozen** |
| Identifiers | `src/lib-utils/xid.ml`, `src/lib-utils/identifier.ml` | `Full.Identifier.Defs` | **frozen** |
| Options | `-D` (`Cond_specialize.parse_define`), `-X` (`src/lib-utils/feature.ml`) | `Full.Options.Defs` | **frozen** |
| UTF-8 decoding | `Sedlexing.Utf8.from_string` in `src/lib-utils/parsing.ml` | `Full.Lex` | implemented (PR #7702) |
| Lexer | `src/lib-wax/lexer.ml`, `src/lib-utils/xid.ml` | `Full.Lex` | implemented (PR #7702) |
| Parser | `src/lib-wax/parser.mly` (semantic actions included) | `Full.Parse` | implemented (`parseTokens`, `parseBytes`, `parseString`) |
| Conditional specialization (`-D`) | `src/lib-wasm/cond_specialize.ml`, `src/lib-wax/cond_specialize.ml` | `Full.Preprocess.Defs` | implemented; tests in `Full.Preprocess.Tests` |
| Front end (parse, then `-D`) | `wax_to_wat` and siblings in `src/bin/main.ml` | `Full.FrontEnd.Defs` | implemented; tests in `Full.FrontEnd.Tests` |
| Typing, symbol resolution, features (`-X`) | `src/lib-wax/typing.ml`, `src/lib-conversion/to_wasm.ml` | lowering project | out of scope |

The upstream driver (`src/bin/main.ml`, `wax_to_wat` and siblings) runs, in this order:
`parse_from_string`, `specialize_wax` (only when there are `-D` bindings), `Typing.f`,
`To_wasm.module_`. The parser never reads the feature set: features are checked during typing
(`src/lib-wax/typing.ml`) and in the conversion. Name resolution and typing are therefore lowering
concerns. A few checks happen at parse time, and the parser reproduces them:

- hint placement (`hinted`);
- the `#[if]`/`#[else]` pairing (`process_stmts`, `lower_fields`);
- `decl_sign`, the exact-marker checks, `u64_of_int_literal` and `page_size_log2`;
- `scalar_storagetype`, `vec_shape` and `data_run`;
- `annotation_ratio`, `target_percent` and `int_of_version_component`;
- the `all`/`any`/`not` condition heads and the `switch` handler target.

## Integration contract

The names and types in the three frozen modules are fixed. A change would need a separate,
announced pull request. The function signatures below are provisional until their pull request
merges. Their shapes are fixed, though the error type may gain fields.

```lean
namespace Silmaril.Wasm.Wax.Full
-- Full.Lex
structure LexError where loc : Loc; message : String
def decodeUtf8 : ByteArray → Except LexError (Array (Char × Nat))   -- scalar, byte offset
def lex : ByteArray → Except LexError (Array LToken)                  -- ends with `.eof`
-- Full.Parse
structure ParseError where loc : Loc; message : String
def parseTokens : Array LToken → Except ParseError (Module Loc)
def parseBytes : ByteArray → Except ParseError (Module Loc)           -- lex ∘ parse
def parseString : String → Except ParseError (Module Loc)
-- Full.Preprocess
def parseDefine : String → Except String (String × CondValue)
inductive CondResult | true_ | false_ | residual (c : Cond)
def evalCond : List (String × CondValue) → Cond → Except String CondResult
def specialize : List (String × CondValue) → Module Loc → Except String (Module Loc)
-- Full.FrontEnd: parse, then specialize under `o.defines` (identity when there are none)
inductive FrontEndError | parse (e : ParseError) | specialize (message : String)
def frontEnd (o : Options) : ByteArray → Except FrontEndError (Module Loc)
```

`lex` consumes the whole input before parsing starts. Upstream lexes lazily, but the Wax lexer
takes no feedback from the parser, so both accept the same inputs. When an input has both a
lexical error and an earlier syntax error, the two may report different errors. The accept or
reject decision is the same.

## C1 coverage matrix

This matrix audits the C1 front end against the pinned Wax `v0.3.0` sources. “Established” means
the implementation has a focused Lean check and a concrete reference fixture or differential
corpus. “Oracle-inconclusive” records a case where `wax format` reaches a parser error before the
lexer result can be observed. “Typer/decompiler” identifies AST constructors that the source
parser does not build. “Unverified” is intentional and marks work that belongs to a later layer.
The authoritative upstream references are [`lexer.ml`](https://github.com/ocsigen/wax/blob/a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047/src/lib-wax/lexer.ml),
[`parser.mly`](https://github.com/ocsigen/wax/blob/a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047/src/lib-wax/parser.mly),
[`ast.mli`](https://github.com/ocsigen/wax/blob/a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047/src/lib-wax/ast.mli),
and the two [`cond_specialize.ml`](https://github.com/ocsigen/wax/blob/a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047/src/lib-wasm/cond_specialize.ml)
and [`cond_specialize.ml`](https://github.com/ocsigen/wax/blob/a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047/src/lib-wax/cond_specialize.ml) files.

### Lexer and UTF-8

| Upstream rule or boundary | Lean implementation | Concrete evidence | Status |
| --- | --- | --- | --- |
| spaces and tabs, CR/LF/CRLF | `Full.Lex.ruleMatch` `.white`, `.newline` | `Lex.Tests` `toks` and `spans`; `tests/wax-full-frontend/differential.sh` parse corpus | established |
| `//` line comments through newline or EOF | `.lineComment` | `Lex.Tests` comment guard; upstream `lexer.ml` `linecomment`; differential corpus | established |
| nested `/* … */` comments | `Lex.comment` and `.blockComment` | `Lex.Tests` nested and unterminated-comment guards; `tests/wax-full/cases/utf8/comments-multibyte.wax` | established |
| punctuation and keyword spellings, longest match and tie order | `Lex.fixedTokens`, `Lex.rules`, `Lex.best` | complete `fixedInventory` guard in `Lex.Tests`; upstream `%token` inventory in `parser.mly` | established |
| decimal/hex integers and decimal/hex/`nan:0x` floats | `Lex.num`, `hexnum`, `int`, `decfloat`, `hexfloat`, `float` | `Lex.Tests` numeric guards; seeded mutation corpus in `tests/wax-full-frontend` | established |
| coarse identifiers followed by XID validation | `Lex.idStart`, `Lex.idCont`, `Identifier.is_valid`, `invalidIdentChar` | `Lex.Tests` Unicode/XID guards; `tests/wax-full/cases/utf8/identifiers-unicode.wax`, `identifier-combining-start.wax` | established |
| strings, character literals, `\\xHH` and `\\u{…}` | `Lex.string`, character branches in `Lex.step` | `Lex.Tests` escape and rejection guards; `tests/wax-full/cases/utf8/char-*` and `escape-*` | established |
| strict RFC 3629 decoding, including malformed bytes in comments and strings | `decodeUtf8`, `Utf8.checkTwo/Three/Four` | `Lex.Tests` malformed-byte guards; `tests/wax-full/cases/utf8/baseline.json`; differential fragments | established |
| parser-invalid source whose lexical stream is still defined | `Lex.lex` before `Parse.parseTokens` | `Lex.Tests` `fn f( {` and `a < b < c`; `tests/wax-full-frontend/README.md` lex-mode rule | established at lexer boundary |
| binary rejects with a syntax error before exposing lexical acceptance | `tests/wax-full-frontend/compare.py` lex classification | all such files are counted as `unconstrained`; no oracle claim is made | oracle-inconclusive |
| malformed UTF-8 plus an earlier lexical/parser error | `decodeUtf8` runs before token scanning | documented diagnostic-order divergence in `Lex.Defs`; acceptance remains checked | oracle-inconclusive diagnostics |

### Grammar and AST forms

The constructor inventory below remains the authoritative source-to-AST map. The focused parser
guards in `Full.Parse.Tests` cover every source-built row, grouped by the grammar family that
constructs it.

| Grammar family | AST forms covered | Lean evidence | Status |
| --- | --- | --- | --- |
| precedence-climbing expressions | unary/binary operators, assignment, calls, paths, indexing, casts, tests, `select`, sequences | `Parse.Tests` precedence section and expression guards | established |
| structured instructions | `block`, `loop`, `while`, `if`, `try*`, `dispatch`, `match`, branches, returns, throws | `Parse.Tests` blocks, control blocks, dispatch, statements sections | established |
| aggregates and literals | structs, arrays, strings, chars, integers, floats, `null`, holes, descriptor forms | `Parse.Tests` literals/structs/arrays and casts sections | established |
| annotations and conditionals | hints, `ifAnnotation`, attributes, field `conditional`, module annotations | `Parse.Tests` hints, conditional compilation, module-field guards; `FrontEnd.Tests` | established |
| module fields | types, aliases, functions, globals, tags, memories, data, tables, elements, imports and import groups | `Parse.Tests` module-fields section and v2 byte-boundary guards | established |
| `contNew`, `contBind`, `resume`, `resumeThrow`, `resumeThrowRef`, `switch` | constructors retained in `Full.Syntax` | explicitly marked typer/decompiler in the constructor inventory; decompiler metadata checked by `Syntax.Tests` | typer/decompiler, no parser fixture expected |
| source-to-AST acceptance over the pinned corpus | all parser productions together | `tests/wax-full-frontend/differential.sh` parse mode over upstream, cram, decompiled and seeded-mutated inputs | established by differential evidence, not a proof |

### Preprocessing and rejection boundaries

| Boundary | Lean implementation | Concrete evidence | Status |
| --- | --- | --- | --- |
| `-D name`, booleans, versions and byte strings | `Preprocess.parseDefine`, `parseDefineBytes` | `Preprocess.Tests` parseDefine and byte-boundary sections | established |
| version integer limits and hexadecimal wrap-around | `Parse.versionComponent?`, `Preprocess.ocamlIntOfString?` | `Parse.Tests` value-boundary guards against `wax format` 0.3.0 | established |
| boolean, version and string condition evaluation | `Preprocess.evalCond` | `Preprocess.Tests` evaluator guards, including residual simplification | established |
| field and statement `#[if]`/`#[else]` splicing, nested walks and guarded attributes | `Preprocess.specialize` | `Preprocess.Tests` specialization guards; `FrontEnd.Tests` driver cases | established |
| malformed escapes, unterminated comments/strings, invalid XID and non-associative operators | `Lex.step`, `Parse.parseTokens` | `Lex.Tests` rejection guards; `Parse.Tests` rejection guards; UTF-8 corpus | established |
| kind-mismatch diagnostics during specialization | `Preprocess.evalCond` and `specialize` return `.error` | `Preprocess.Tests` string-as-boolean/version mismatch guards; `FrontEnd.Tests` `debug=s` | established as acceptance/rejection, diagnostic presentation differs |
| typing, name resolution, feature validation and lowering failures | outside C1 (`Full` parser/preprocessor stop before typing) | conformance and lowering suites cover later layers | unverified here by design |
| universal parser soundness and universal preprocessing correctness | no theorem currently claims either | per-source/corpus differential evidence only | unverified |

### Parser notes

`Full.Parse` is recursive descent with precedence climbing, and its module docstring lists how
it reproduces Menhir's precedence resolutions. Since contract v2 the AST represents every
upstream value exactly. A hexadecimal version component in `[2^62, 2^63)` wraps to a negative
`Cond.version` component, as OCaml's `int_of_string` does. Import module names and condition
strings keep their raw bytes.

Source locations follow Menhir's `$sloc` where the semantic actions use it. They are best effort
and do not affect what the parser accepts.

## Conditional specialization

`Full.Preprocess.Defs` transcribes both upstream files: `parse_define` (with OCaml's
`int_of_string_opt` for version components), the partial evaluator `eval` and the module walk.
The walk splices determined `#[if]`/`#[else]` groups at statement and field level and resolves
per-attribute guards. It recurses into exactly the nodes upstream does: data, element, type and
alias fields, memory data and table initializers are left alone. `specialize` is the identity
when there are no bindings, as the driver skips the pass then. The recursion is structural, so
every function is total.

Three differences in presentation, none of which changes which programs are accepted:

- Upstream reports a kind mismatch as an error diagnostic and then fails the compilation. Here
  `specialize` and `evalCond` return `.error` carrying all the messages.
- The removed byte ranges, which upstream uses only to drop comments, are not computed.
- Upstream's `assert false` for a conditional in an expression position becomes an `.error`.

The module-level tests mirror runs of the `wax` 0.3.0 release binary (SHA-256
`b30db250…7c9ed`) with `-D` on the same source, recorded in the test file.

## Contract v2 (decompilation and rendering)

Contract v2 is a deliberate, announced change to the frozen modules, so that Wasm-to-Wax
decompilation (`src/lib-conversion/from_wasm.ml`) and rendering (`src/lib-wax/output.ml`) can
build and print every upstream form with the same AST:

| Change | Why |
| --- | --- |
| `Expectation`, `DecompInfo` (`loc`, `expected`), `DecompInfo.ofLoc` and `DecompInfo.erase` | Upstream's decompiler-only `expected` field, carried in the `info` parameter (`Instr DecompInfo`). `Instr` keeps its three upstream fields `desc`, `info` and `hints`. See the next section. |
| `InstrDesc.mapInfo`, `Instr.mapInfo`, `ModuleField.mapInfo`, `Module.mapInfo` | Change the `info` of every instruction: attach a claim, erase it, or replace locations with a typer's types. |
| `Instr.ofDesc d info` (parser shape) and `Instr.noLoc d` (`no_loc_instr`) | Smart constructors, so producers do not spell out the defaults. |
| `Loc.dummy`, `Loc.isDummy` and `Located.noLoc` | Upstream `dummy_loc`, the location of synthesized nodes. It is the impossible span `[1, 0)`, which no parsed node has. |
| `Cond.version : Int × Int × Int` | OCaml `int` semantics, including the hexadecimal wrap-around. |
| `Cond.string`, `ModuleField.import_`, `ModuleField.importGroup` hold `Located (List UInt8)` | OCaml strings are bytes, and a `\xNN` escape can make them invalid UTF-8. |
| `CondValue.string : List UInt8`, `parseDefineBytes` (`parseDefine s = parseDefineBytes s.toUTF8.toList`) | A `-D` value is an OCaml string too, and a command-line argument need not be UTF-8. `wax -D x=<0xff>` matches `#[if(x = "\xff")]`. |

Everything else in v1 is unchanged.

The two documented divergences are closed by these changes, and the following fixtures check
them against the 0.3.0 binary:

- `Parse/Tests.lean`, "Value boundaries": a decimal version at `max_int`, hexadecimal versions
  at `2^62 - 1`, `2^62` (which wraps) and `2^63 - 1`, the out-of-range rejections, and `\xNN`
  and `\u{…}` bytes in condition strings and import names.
- `Preprocess/Tests.lean`, "Byte boundaries": byte comparison of `-D` values against condition
  strings, with UTF-8 and non-UTF-8 values.

These are the only type changes. The lexer, the `Instr` fields, the location type and every
other constructor are unchanged.

### Location erasure

Two kinds of erasure apply to the full AST:

- **Decompiler claims:** `DecompInfo.erase`, through `Module.mapInfo`, defined here.
- **Source spans:** `relocModule` and `SameUpToLoc` (#7759, `Full.Relocate`). `relocModule l`
  replaces every `Loc` with `l`, and `SameUpToLoc` is equality up to locations.

A synthesized node is located at `Loc.dummy`; `Instr.noLoc` and `Located.noLoc` build one. The
canonical location-erased form of a module is therefore `relocModule Loc.dummy m`. Producers
(the decompiler) and readers (renderer-to-parser readback, the fragment inclusion) compare
modules with `SameUpToLoc` instead of defining their own sentinel. #7759 builds unchanged on
contract v2.

### The `expected` field: lifetime and erasure

Upstream `instr` has a fourth field, `expected : expectation`. Its whole lifetime is inside
decompilation (`wat_to_wax` and `wasm_to_wax` in `src/bin/main.ml`):

1. `From_wasm.module_` sets it. `Recorded t` is the type that the source opcode states;
   `Contextual` is a deliberate non-claim.
2. `Typing.f ~width_check` compares it with the inferred type. It runs `Repair` by default and
   `Report` under `--debug width-check`. On a mismatch it pins the value with an identity cast,
   which is ordinary Wax syntax, so the claim becomes redundant.
3. `Typing.erase_types` and the printer drop it. It is never printed, so re-parsing the output
   yields `Unset` everywhere.

Two other readers remain. `To_wasm` uses a recorded width only as a fallback when it lowers a
decompiled AST in memory without re-parsing it. The typer also uses it to keep a cast whose
operand still needs a width pin. Neither reader fires on parsed source.

So the field is not part of the source language, and the contract does not put it on parsed
source: the parser produces `Module Loc`, with no claim anywhere. The decompiler works on
`Module DecompInfo`, then erases with `Module.mapInfo DecompInfo.erase` after width
reconciliation. Proof obligations about decompile-then-recompile round trips are stated on the
erased `Module Loc`, which is what a re-parse of the printed output produces. The pins that
reconciliation inserts are ordinary `cast` nodes, so nothing the claim protects is lost by
erasing it. `Syntax/Tests.lean` checks that attaching and erasing is the identity on a parsed
module. Every constructor of every upstream type is present, the six
built only by the typer and decompiler included, so the decompiler can produce them and the
renderer can print them.

### Forms that carry stack shape or types

These forms are what a decompiler must emit, and a renderer must print, so that recompiling
reproduces the same stack shape and the same instruction widths. Each row gives the number of
times `from_wasm.ml` mentions the constructor, as a measure of how much the decompiler relies on
it.

| Form | Uses in `from_wasm.ml` | What it preserves |
| --- | --- | --- |
| `DecompInfo.expected` (`recorded`, `contextual`) | 6 / 18 | The opcode's stated width, for literals and operators whose Wax spelling is width-polymorphic. It is consumed and pinned by width reconciliation, then erased. |
| `hole` (`_`) | 19 | A value taken from the operand stack: stack-polymorphic code and values flowing between statements. |
| `sequence` (`(a, b, …)`) | 96 | Several values pushed in order: multi-value results and the arguments of blocks with parameters. |
| `cast e (.ascribed t)` (`(e : t)`) | 10 | A static type assertion that lowers to no instruction. It grounds a hole or a bottom-typed value at type `t`. |
| `cast e (.signedtype …)`, `cast e (.valtype …)` | 34 (all `Cast`) | Numeric conversions, with signedness and `_strict` (trapping or saturating). |
| `let_ [(none, some t)] (some e)` (`_: t = e`) | 6 (all `Let`) | `drop` of a value at a pinned width. |
| `int`, `float` (source text) | 12 / 2 | Literal spelling. The width comes from `expected` or from context. |
| `FuncType` of `block`, `loop`, `if_`, `tryTable` and the others | — | Block parameters and results, which make up the stack signature of structured control. |
| `br`, `brTable`, `return_` with values; `brOnNull`, `brOnNonNull`, `brOnCast*`, `brOnCastDescEq*` | — | The values that branches carry. `brTable`'s last label is the default. |
| `select` | 13 | `select`, with its operand order. |
| `set` with `some op` | 2 | Compound assignment, which round-trips as `get`, op, `set`. |
| `tryCatch` arms' `types` | 1 | Each arm's entry stack. The typer fills it, and re-lowering reads it. |
| `contNew`, `contBind`, `resume`, `resumeThrow`, `resumeThrowRef`, `switch` | 3 / 2 / 3 / 3 / 3 / 2 | Stack switching. Built only by the typer and decompiler. |
| `labelled`, `path` | 1 / 1 | Memory-access immediates (`offset:`, `align:`, `lane:`) and intrinsics (`i64::add128`). |
| `string (some t)`, `char` | 18 / 6 | `array.new_fixed` of bytes and `i32.const` code points. |
| `Hints` | — | Branch-hint and compilation-hint metadata. |
| `ifAnnotation`, `conditional`, `Attribute.guard` | 12 / 3 | The `(@if …)` conditional annotations of WAT. |
| `moduleAnnotation`, `typeAlias`, the `..` splice field | 3 / 5 / — | Module name, features, value-type aliases and inherited struct fields. |

## Constructor inventory

The tables below cover every constructor of the parsed AST, with the line of
`src/lib-wax/ast.mli` (or of the named file) where upstream declares it. The **Built by** column
names the `parser.mly` production that builds the constructor. *typer* means the parser never
builds it: `Typing` or the decompiler creates it, and the full-layer parser does not produce it
either.

### `instr_desc` (`InstrDesc ι`)

| Line | Upstream | Lean | Built by (surface syntax) |
| --- | --- | --- | --- |
| 115 | `Block` | `block` | `blockinstr`: `'l: do bt? { … }` |
| 120 | `Loop` | `loop` | `blockinstr`: `'l: loop bt? { … }` |
| 125 | `While` | `while_` | `blockinstr`: `'l: while c { … }`, `while c : (step) { … }` |
| 133 | `If` | `if_` | `blockinstr`: `'l: if c => bt? { … } else { … }` |
| 140 | `TryTable` | `tryTable` | `blockinstr`: `try bt? { … } catch [ … ]` |
| 146 | `Try` | `try_` | `blockinstr`: `try_legacy bt? { … } catch { t => { … } … _ => { … } }` |
| 155 | `TryCatch` | `tryCatch` | `blockinstr`: `try bt? { … } catch { t => { … }, t & => { … }, _ => … }` |
| 166 | `Unreachable` | `unreachable` | `statement`: `unreachable` |
| 167 | `Nop` | `nop` | `statement`: `nop` |
| 168 | `Hole` | `hole` | `plaininstr`: `_` |
| 169 | `Null` | `null` | `plaininstr`: `null` |
| 170 | `Get` | `get` | `plaininstr`: `x` |
| 173 | `Path` | `path` | `plaininstr`: `x::y` |
| 181 | `Set` | `set` | `statement`: `x = e`, `x op= e` |
| 182 | `Tee` | `tee` | `plaininstr`: `x := e` |
| 183 | `Call` | `call` | `plaininstr`: `e(args)` |
| 184 | `TailCall` | `tailCall` | `statement`: `become e(args)` |
| 187 | `Labelled` | `labelled` | `argument`: `name: e`, `tag: e` |
| 188 | `Char` | `char` | `plaininstr`: `'c'` |
| 189 | `String` | `string` | `plaininstr`: `"…"`, `t#"…"` |
| 190 | `Int` | `int` | `plaininstr`: `INT` |
| 191 | `Float` | `float` | `plaininstr`: `FLOAT`, `inf`, `nan` |
| 192 | `Cast` | `cast` | `plaininstr`: `e as t`; `parenthesized_expression`: `(e : t)` |
| 193 | `CastDesc` | `castDesc` | `plaininstr`: `e as ?descriptor(d)` |
| 194 | `Test` | `test` | `plaininstr`: `e is rt` |
| 195 | `NonNull` | `nonNull` | `plaininstr`: `e!` |
| 198 | `Struct` | `struct` | `plaininstr`: `{t| f: e, …}`, `{f: e, …}`, `{}` |
| 199 | `StructDefault` | `structDefault` | `plaininstr`: `{t| ..}`, `{..}` |
| 200 | `StructDesc` | `structDesc` | `plaininstr`: `{descriptor(d)| …}` |
| 201 | `StructDefaultDesc` | `structDefaultDesc` | `plaininstr`: `{descriptor(d)| ..}` |
| 202 | `StructGet` | `structGet` | `plaininstr`: `e.f` |
| 203 | `GetDescriptor` | `getDescriptor` | `plaininstr`: `e.descriptor` |
| 204 | `StructSet` | `structSet` | `plaininstr`: `e.f = e'` |
| 205 | `Array` | `array` | `array_body`: `[t| e; n]` |
| 206 | `ArrayDefault` | `arrayDefault` | `array_body`: `[t| ..; n]` |
| 207 | `ArrayFixed` | `arrayFixed` | `array_body`: `[t| e, …]` |
| 208 | `ArraySegment` | `arraySegment` | `array_body`: `[t| d @ off; n]` |
| 209 | `ArrayGet` | `arrayGet` | `plaininstr`: `e[i]` |
| 210 | `ArraySet` | `arraySet` | `plaininstr`: `e[i] = v` |
| 211 | `BinOp` | `binOp` | `plaininstr`: the 31 infix operators |
| 212 | `UnOp` | `unOp` | `plaininstr`: `!e`, `+e`, `-e` |
| 213 | `Let` | `let_` | `statement`: `let …`, `_ = e`, `_: t = e` |
| 214 | `Br` | `br` | `statement`: `br 'l e?` |
| 215 | `Br_if` | `brIf` | `branch_expr`: `br_if 'l e` |
| 216 | `Br_table` | `brTable` | `statement`: `br_table ['a, …, else 'd] e` |
| 217 | `Dispatch` | `dispatch` | `blockinstr`: `dispatch e [ … ] { 'l: { … } … }` |
| 223 | `Match` | `match_` | `blockinstr`: `match e { p => { … } … _ => { … } }` |
| 228 | `Br_on_null` | `brOnNull` | `branch_expr` |
| 229 | `Br_on_non_null` | `brOnNonNull` | `branch_expr` |
| 230 | `Br_on_cast` | `brOnCast` | `branch_expr` |
| 231 | `Br_on_cast_fail` | `brOnCastFail` | `branch_expr` |
| 232 | `Br_on_cast_desc_eq` | `brOnCastDescEq` | `branch_expr`: `br_on_cast 'l ?descriptor(d) e` |
| 234 | `Br_on_cast_desc_eq_fail` | `brOnCastDescEqFail` | `branch_expr` |
| 236 | `Throw` | `throw` | `statement`: `throw t(args)` |
| 237 | `ThrowRef` | `throwRef` | `statement`: `throw_ref e` |
| 238 | `ContNew` | `contNew` | *typer* (from a method call) |
| 239 | `ContBind` | `contBind` | *typer* |
| 240 | `Suspend` | `suspend` | `plaininstr`: `suspend t(args)` |
| 241 | `Resume` | `resume` | *typer* (folds `On`) |
| 242 | `ResumeThrow` | `resumeThrow` | *typer* |
| 243 | `ResumeThrowRef` | `resumeThrowRef` | *typer* |
| 244 | `Switch` | `switch` | *typer* |
| 245 | `On` | `on` | `plaininstr`: `e on [ … ]` |
| 248 | `Return` | `return_` | `statement`: `return e?` |
| 249 | `Sequence` | `sequence` | `plaininstr`: `(e, e, …)` |
| 250 | `Select` | `select` | `plaininstr`: `c ? a : b` |
| 251 | `If_annotation` | `ifAnnotation` | `cond_stmt` + `process_stmts`: `#[if(c)] { … } #[else] { … }` |

Fields of `instr` (line 274): `desc`, `info` and `hints` become `Instr.mk desc info hints`.
The decompiler-only `expected` travels in `info`: a decompiled instruction is
`Instr DecompInfo`, and `DecompInfo` pairs the location with an `Expectation`. `expectation`
(lines 257–269: `Unset`, `Contextual`, `Recorded`) is `Expectation.unset`, `contextual` and
`recorded`.

`trycatch_arm` (line 302) is `TryCatchArm.mk tag ref types body`. `catch` (lines 103–106) is
`Catch.catch`, `catchRef`, `catchAll` and `catchAllRef`. `on_clause` (line 108) is
`OnClause.onLabel` and `onSwitch`. `match_pattern` (line 112) is `MatchPattern.matchCast` and
`matchNull`.

### Operators and cast types

- `unop` (line 60): `Neg`, `Pos` and `Not` are `UnOp.neg`, `pos` and `not`.
- `binop` (lines 63–79): `BinOp.add`, `sub`, `mul`, `div`, `rem`, `and`, `or`, `xor`, `shl`,
  `shr`, `eq`, `ne`, `lt`, `gt`, `le` and `ge`. The signage arguments are kept as upstream has
  them.
- `casttype` (lines 83–91): `CastType.valtype`, `functype`, `signedtype` (with `NumType`) and
  `ascribed`.

### Types (`src/lib-wasm/ast.ml`, `Make_types`, lines 138–225)

| Upstream | Lean |
| --- | --- |
| `heaptype`: `Func`, `NoFunc`, `Exn`, `NoExn`, `Cont`, `NoCont`, `Extern`, `NoExtern`, `Any`, `Eq`, `I31`, `Struct`, `Array`, `None_`, `Type`, `Exact` | `HeapType.func` … `none`, `type_`, `exact` |
| `reftype` | `RefType` |
| `valtype`: `I32`, `I64`, `F32`, `F64`, `V128`, `Ref`, `Alias` | `ValType.i32` … `ref`, `alias` |
| `functype` | `FuncType` (params located, optionally named) |
| `packedtype`, `storagetype`, `fieldtype` | `PackedType`, `StorageType`, `FieldType` (`mut` is `mutable`) |
| `comptype`: `Func`, `Struct`, `Array`, `Cont` | `CompType.func`, `struct`, `array`, `cont` |
| `subtype` | `SubType` (with `descriptor` and `describes`) |
| `rectype` | `RecType` |
| `splice_field_name`, `splice_field`, `is_splice_field` (`src/lib-wax/ast.ml`) | `spliceFieldName`, `spliceField`, `isSpliceField` |

### Conditions and hints

- `cmp_op` and `cond` (`src/lib-wasm/ast.ml` 527–537) are `CmpOp` and `Cond.var`, `string`,
  `version`, `and`, `or`, `not` and `cmp`.
- `Hints.t` (`src/lib-wasm/hints.mli`) is `Hints` with `branch`, `freq` (the wire byte) and
  `targets` (whole percentages). `'a hint` is `Hint α`.

### Module level

| Line | Upstream | Lean |
| --- | --- | --- |
| 320 | `attribute` | `Attribute` (`name`, `value`, `guard`, `span`) |
| 341–356 | `import_kind`: `Import_func`, `Import_global`, `Import_tag`, `Import_memory`, `Import_table` | `ImportKind.func`, `global`, `tag`, `memory`, `table` |
| 360 | `import_decl` | `ImportDecl` |
| 367–370 | `data_elem`: `Data_string`, `Data_run`, `Data_v128` | `DataElem.string`, `run`, `v128` (`V128`, `V128Shape` from `src/lib-utils/v128.mli`) |
| 374 | `memdata` | `MemData ι` |
| 380–381 | `datamode`, `elemmode` | `DataMode ι`, `ElemMode ι` |
| 384 | `Type` | `ModuleField.type_` |
| 387 | `Type_alias` | `typeAlias` |
| 388 | `Func` | `func` |
| 395 | `Global` | `global` (field `def` is `init`) |
| 402 | `Tag` | `tag` |
| 408 | `Memory` | `memory` |
| 419 | `Data` | `data` |
| 425 | `Table` | `table` |
| 433 | `Elem` | `elem` |
| 441 | `Import` | `import_` |
| 447 | `Import_group` | `importGroup` |
| 454 | `Module_annotation` | `moduleAnnotation` |
| 455 | `Conditional` | `conditional` |
| 464 | `module_` | `Module ι` |

Lean has no polymorphic variants, so the upstream `` [`I32 | `I64] `` address type is `AddrType`.
Limits are `Limits = UInt64 × Option UInt64`. A page size is stored as its base-2 logarithm, as
upstream stores it.

## Location erasure

`Full.Relocate.Defs` defines `relocModule l : Module Loc → Module Loc`. It replaces every source
location in a module with `l` and changes nothing else. It covers all of the AST: `Located`
wrappers, identifiers and labels (including those inside types, hints, conditions, clauses,
data runs and `v128` lanes), instruction `info`, hint spans, attribute spans and guards. The
per-class functions (`relocInstr`, `relocField`, `relocValType`, …) are public too.

`Full.Relocate.Thms` proves `relocModule_relocModule`: relocating twice is relocating once. It
also defines `SameUpToLoc`, equality up to locations, with `sameUpToLoc_iff`: the relation can
be checked at any one location, and it is an equivalence. Parser round trips, decompiler readback
and the fragment inclusion (#7721) use it to compare ASTs while ignoring locations.
Check: `lake build --wfail Silmaril.Wasm.Wax.Full.Relocate.Thms`.

## Checks

`lake build --wfail Silmaril.Wasm.Wax.Full.Syntax.Defs Silmaril.Wasm.Wax.Full.Token.Defs
Silmaril.Wasm.Wax.Full.Options.Defs Silmaril.Wasm.Wax.Full.Identifier.Defs
Silmaril.Wasm.Wax.Full.Preprocess.Tests`

## Quoting a module in Lean

`wax_module% "…"` elaborates Wax source text to an explicit `Silmaril.Wasm.Module` term by
running `Pipeline.compile` at elaboration time and reading its bytes with the Core 3.0
decoder, so it accepts what both phases accept. It is opt-in and adds nothing to the layers
above. Its `Failure` keeps four kinds apart: a rejection by this pipeline (no claim about the
reference), a lane that does not lower a construct yet, output this development's own target
validator rejected (`Error.invalid`, a defect here), and a Core 3.0 decoder rejection on the
emitted bytes. See [Wax quotation](wasm-wax-quotation.md).
