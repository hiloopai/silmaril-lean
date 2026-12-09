# Wax full lowering: text layer (tracks T3 and T4)

This is the text side of the full Wax 0.3.0 lowering described in
[wasm-wax-full-lowering.md](wasm-wax-full-lowering.md). The reference is
[ocsigen/wax](https://github.com/ocsigen/wax) at commit
`a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047` (release `v0.3.0`), introduced in
[Wax: A User-Friendly Syntax for WebAssembly](https://tarides.com/blog/2026-11-26-wax/).

It works on the published contracts and defines no data types of its own:
- the text-instance spelling and module, `Target.Text.Defs` and `Target.TextModule.Defs`
  (`Spelling.text`, `TIdx`, `TTypeUse`, `TConst`, `TV128`, `Text.Module`);
- the target shape, `Target.Module.Defs` (`Output`: payload, metadata and encoding);
- the writer, `Binary.Module.Defs`, and the hint join, `Target.Join.Defs`.

It provides two things:
- **T3**, a resolver from `Text.Module` to `Output`;
- **T4**, a WAT printer for `Text.Module`, with two output modes.

## Modules

| Module | Contents | Upstream |
| --- | --- | --- |
| `Text.Escape.{Defs,Thms}` | String-literal escaping (readable UTF-8, or every byte as `\hh` for non-text bytes), `idchar`, the `$id` / `$"…"` spelling, and readers for both | `unicode.ml` `escape_string`, `lexer.ml`, `output.ml` `id_string` |
| `Text.Resolve.Defs` | Instruction-level resolution: names, labels, fields, aliases, block-type normalization, type uses with implicit types, literals, `TInstr → BInstr` | `text_to_binary.ml` `instr`, `parser.mly` `block_type` |
| `Text.Resolve.Module.Defs` | `module_ : Options → Text.Module → Except String Output` | `text_to_binary.ml` `module_` |
| `Text.DeclareRefs.Defs` | Declares the functions that bodies reference with `ref.func` | `declare_refs.ml` |
| `Text.Aliases.Defs` | Expands value-type aliases and drops their definitions | `Ast_utils.expand_type_aliases` |
| `Wat.Mnemonic.{Defs,Thms}` | Mnemonic and natural-alignment tables. Each is defined exactly where T1's encoder has an opcode. | `output.ml`, `simd.ml` |
| `Wat.Render.Defs` | Types, type uses, limits, hints, and flat instruction lines with upstream's 78-column line filling | `output.ml`, `printer.ml` |
| `Wat.Module.Defs` | `renderModule : Mode → Text.Module → Except String String` | `output.ml` `modulefield`, `prepare` |
| `Wat.Portable.Defs` | The opt-in portable WAT profile (`-f wat --desugar --portable`): `prepare`/`print`, the repairs of the conformance inventory (see *Portable WAT profile*) | — (not upstream) |
| `Wat.TypeSection.Defs` | F1: `hoist`, the type section first, in binary index order | — (not upstream) |
| `Wat.Tests`, `Wat.ModuleTests` | Golden tests, described below | — |

## Output modes

- **`Mode.wax`** prints what `wax -i wat -f wat --unfold` prints, Wax extensions included:
  `(@type $a)` alias uses and definitions, `(@feature …)`, `(@string …)` and `(@if …)`.
- **`Mode.plain`** prints what `wax --unfold --desugar` prints:
  - aliases are expanded;
  - functions referenced only from bodies are declared;
  - `(@feature …)` is dropped (it only fills the `target_features` custom section);
  - `(@string …)` and `(@if …)` are rejected (see *The `@string`/`@if` boundary*).

  Plain mode removes the Wax-only syntax. It does **not** make the text WebAssembly 3.0
  Core WAT. What a reader needs is computed per module by `Wat.Plain.plainProfile`:
  - **Proposals.** The post-3.0 proposals the payload uses (`Target.Module.proposals`)
    bring their own text syntax:
    - threads: `shared`, atomics;
    - stack switching: `cont`, `resume`, …;
    - wide arithmetic: `i64.add128`, …;
    - custom descriptors: `(exact …)`, `descriptor`, `ref.cast_desc_eq`, …;
    - custom page sizes: `(pagesize n)`;
    - legacy exceptions: `try … catch`.
  - **Compact imports.** The text syntax of the compact-import-section proposal:
    `(import "m" (item …) …)`.
  - **Annotations.** The `(@metadata.code.…)` hint annotations. A WebAssembly 3.0 reader
    treats every annotation as whitespace. Under the formal grammar
    (`Formats.SExpEncoding.Wat`, Core 3.0 profile), the reading of a plain rendering is
    the reading of the same module without its hints; this is checked on every fixture.
    A reader that implements a hinting proposal turns the annotation into a custom
    section. `wasm-tools` 1.262.0 implements `branch_hint` only, and drops
    `instr_freq`, `call_targets` and `compilation_priority`.

  A module whose profile is empty is plain Core 3.0 WAT. Among the fixtures that is
  `boundary.wat` after specialization and desugaring. The other three are not:
  - `text` needs three hint annotations;
  - `families` needs five proposals and branch hints;
  - `module` needs threads, custom descriptors and custom page sizes, compact imports,
    and all four annotations.

Both modes keep type uses as written: an explicit `(type $t)` stays, and so does an inline
signature. Both keep hints on their instructions.

### Portable WAT profile (`-f wat --desugar --portable`)

The driver has three WAT outputs:
- **Default, `-f wat`:** `Mode.wax`, upstream's Wax WAT.
- **`-f wat --desugar`:** `Mode.plain`, upstream's plain WAT.
- **Opt-in, `-f wat --desugar --portable`:** the **portable** profile
  (`Pipeline.compileWatPortable`, `Wat.Portable`). It is `Mode.plain` with repairs
  applied, so that the text reassembles to the same binary under standard tools
  (`wasm-tools` 1.262). It is therefore **not** upstream's text.

The first two are unchanged by the profile: `Wat.renderModule` and `Pipeline.compileWat`
are not edited, `tests/wax-full/xfail/wax-full-lean.txt` still lists their 21 `wat`
limits, `modules.py` and `stitch.py` still compare them with upstream exactly, and
theorems about `compileWat … .plain` describe that function.

The profile's repairs are the text families of the conformance inventory of the 21 `wat`
limits (F1–F6). F7, the DataCount section, is not a text repair: it stays the harness's
separate, opt-in `wat_datacount_normalized` observation. The profile's expected failures
are `tests/wax-full/xfail/wax-full-lean-portable.txt`, judged by the same exact `wat`
check. So far the profile repairs F1.

**F1: the type section in binary index order (`Wat.TypeSection.hoist`).**
- **Why.** An inline signature with no defined type of its shape creates an *implicit*
  type. The binary, like upstream's, numbers implicit types after the explicit ones, in
  resolver order: imports, function declarations, bodies, the other fields, and tags last.
  A WAT reader such as `wasm-tools` numbers them in text order. When a tag precedes the
  functions in the text, the type section reads back permuted. Upstream's `--desugar` has
  this defect: 10 corpus cases (`exceptions/{tag_decls, tag_result, try_void_propagate,
  structured_try, try_fallthrough, throw_ref, try_table_branch, try_legacy}`,
  `stack-switching/{resume_throw, switch}`) declare it as a WAT limit.
- **How.** `hoist` expands value-type aliases (as plain rendering does anyway) and
  resolves the module (`Resolve.module_`). It then prints, first, every explicit
  `(type …)`/`(rec …)` field in order, then one unnamed `(type (func …))` per implicit
  type, in the binary's numbering, then every other field in order. Each type's position
  is its binary index.
- **Pins.** A reader resolves an inline use to the first defined function type *spelled*
  like it (parameter names aside) that is alone in its recursion group, final and without
  a supertype (the GC text format's abbreviation rule, and `Resolve.explicitTypes`'s
  eligibility); the resolver compares resolved signatures. They
  disagree when a use spells a reference differently from the type it resolves to, e.g.
  `(ref 0)` against `(ref $t)`. `hoist` gives such a use an explicit `(type x)`, the
  resolver's index, and leaves every other use as written. A reference in an added type is
  spelled `$name` when the type has one, as the lowering spells inline uses, so the
  lowering's own uses need no pin: none in the corpus is pinned (sweep below).
- **What else changes:** nothing. `tests/wax-full/text/portable.py` states the relation
  exactly (`same_up_to_f1`), with unit tests:
  - the non-type fields are identical and in the same order;
  - the explicit type fields are identical, in order, and come first;
  - only unnamed `(type (func …))` fields are added, after them.

  A pinned use is outside this relation, so the sweep would report it as `DIFF`.
  Text outside a top-level form (bare tokens, a string, a stray `)`), at the top level
  or between a module's fields, makes the relation fail; it is never skipped.

  **Limits:** the relation is syntactic. It splits forms by parentheses and string
  literals only. It drops whole-line `;;` comments, but it does not parse trailing `;;`
  comments or block comments `(; … ;)`. It checks only that an added type starts with
  `(type (func`, not that the added types are the binary's implicit types; reassembly
  checks that. The `collapse` variant also collapses whitespace inside strings.
- **Failure modes.** Since `hoist` resolves the module, the profile refuses a module that
  the resolver rejects even though upstream's plain printer would print it. The binary
  path runs the same resolver.
- **What is not claimed.** There is no proof that `hoist` preserves every index for every
  module and reader. The reader model (first same-spelled eligible function type) is an assumption,
  checked only on the fixtures and the corpus below with the pinned `wasm-tools`.

**Evidence for F1.**
- `Wat.TypeSectionTests` (`#guard`, constructed IR) checks the order of the hoisted and
  added types and their spelling. It also checks that `Resolve.module_` gives the same bytes
  before and after `hoist`. Its adversarial fixtures are:
  - `mixedRefs`: `(ref $t)` and `(ref 0)` for one type, pinned to `(type 1)`;
  - `dupExplicit`: duplicate explicit signatures, nothing pinned;
  - `recShadow`: a recursion-group member of the same shape, not matched, not pinned;
  - `blockAndIndirect`: numeric block and `call_indirect` signatures, pinned.
- `modules.py` item 14 reads those fixtures' portable WAT back with the pinned `wasm-tools`
  to their pinned bytes. Control: without their pins, `mixedRefs` and `blockAndIndirect`
  read back to other sections, so the pins are what keep their indices. `recShadow` reads
  back unpinned to its interned type: `wasm-tools` skips the group member too.
- The pinned harness with the profile (`--wat --wat-arg=--desugar --wat-arg=--portable
  --xfail tests/wax-full/xfail/wax-full-lean-portable.txt`), at `main` `8e3a4d2573` (2026-12-08):
  471 cases, `pass=1353 xfail=11 fail=0 xpass=0 unchecked=3`, with 459 cases passing every
  check, 11 with one expected failure, and 1 partly unchecked (the reference crash). The
  upstream plain run (`--wat --wat-arg=--desugar --xfail
  tests/wax-full/xfail/wax-full-lean.txt`) is unchanged: `pass=1343 xfail=21`, with 449
  cases passing every check. Its per-case outcomes (`--profile-out`) are byte-identical to
  those of the driver built from `main`, and so are those of the default mode (`--wat`
  alone, with no expected-failure list: `pass=1338 fail=26 unchecked=3` on both, the same
  26 `wat` failures). The 10 cases above pass the exact `wat` check (non-custom sections byte-identical
  after `wasm-tools parse`), and no other check changes.
- `sweep.py`, same commit, this driver against the one built from `main`:
  - `wax` and `plain` renderings: identical to `main`'s, case by case (193 `same`, 6
    `whitespace-collapsed`, 24 `DIFF`; 209 `same`, 7 `whitespace-collapsed`, 7 `DIFF`).
  - `portable`: 201 `same-up-to-F1`, 7 `whitespace-collapsed-up-to-F1`, 8 `same` (no
    implicit type), and 7 `DIFF`, exactly the cases that are `DIFF` in `plain`. No
    rendering is `DIFF` in `portable` alone, so no corpus use is pinned.
- In CI, the `wax-full-lean` check target (`make check`) runs, after `stitch.py`, the pinned
  harness on the `exceptions` and `stack-switching` families with the profile and no
  expected-failure list: 42 cases, 122 checks, all passing. The driver built from `main`
  without F1 fails exactly the 10 F1 `wat` checks there.
- `modules.py` with `WAX_CANDIDATE_STRICT=all` still compares the upstream modes exactly:
  every guard configuration's Wax WAT, `--desugar` and binary are `same` or `refused`.

This is reassembly evidence from one reader (`wasm-tools`), not a proof.

The layout is flat, one instruction per line, which is lossless; the folded layout of
`folding.ml` is not reproduced. Fields follow upstream's layout, including its breaks of
long type definitions and recursion groups, and the one-line fields inside an `(@if …)`
clause.

## Resolution (T3)

`module_` follows upstream's `module_` field for field.
- **Pass 1.** It builds every index space in field order, with imports expanded from their
  compact groups, and the struct field names and alias definitions.
- **Pass 2.** It then fills the target shape:
  - **Payload.** Bodies carry no hints. Names inside types are erased.
  - **Implicit types.** These are appended after the explicit types as singleton final
    groups, in upstream's order: imports, function declarations, function bodies, table
    initializers, globals, element segments, data segments, then tags. This is not the
    text format's textual order (see below).
  - **Inline definitions.** Inline table segments and inline memory data become active
    segments, in field order. Inline exports are placed in field order.
  - **Metadata.** Hints are keyed by instruction ordinal (`Target.detachHints`). It also
    holds each function's compilation priority and the `name` maps: module, functions,
    locals with parameters, labels in pre-order, types, fields, tags, globals, tables,
    memories, data and elements. Each distinct `(@feature …)` becomes one `+name`
    `target_features` entry.
  - **Encoding.** Compact import groups become `ImportGroup`s when
    `Options.compactImports` is set (`-X compact-import-section`).
- **`Declare_refs`.** By default, upstream's `Declare_refs` pass runs first, as `wax` does
  for WAT input.

Constants are read through the repository's literal readers
`Tools.Wast.Json.{intLit?, natLit?, floatLitFast?}`. These are sound for the spec's
`Text.IN`, `Text.UN` and `Text.FN`. Where `floatLitFast?` rejects a float literal that the reference
compiler accepts in Wax source, the resolver follows the reference
(`Resolve.referenceFloatBits?`, after `Number_parsing`). A finite magnitude beyond the
format's range becomes infinity, and a NaN payload is masked to the significand, so
`nan:0x0` and an over-wide payload become infinity. The renderer prints such literals
unchanged, as the reference does. Their WAT is then outside the text format: `wasm-tools`
and the reference's own reader reject it, as the corpus records.

Compared with upstream, resolution is stricter in two places:
- a name bound twice in one space is an error;
- an inline signature after `(type x)` must match type `x`.

It is also more lenient in one: a type use with neither part is the empty signature.
Unknown names, cyclic or unknown aliases, unreadable literals, `(@string …)` globals and
`(@if …)` fields are errors.

## Evidence: what is proved, what is checked, what is neither

1. **Proved for all inputs: explicit type uses survive resolution** (`Text.Resolve.Thms`).
   - `typeUse_explicit`: `(type x)`, with or without an inline signature, resolves to the
     index `x` denotes, and adds no implicit type.
   - `blockType_explicit`: a type-index block type stays a type-index block type with that
     index.
   - `module_explicitTypeUse`: in every successful `module_`, the function section has one
     entry per defined function. A function declared with `(type x)` gets the index `x`
     denotes in the module's type space.
2. **Proved for all inputs: the lexical image** (`Text.Escape.Thms`), stated against the
   repository's formal WAT lexical grammar, not this track's own reader:
   - `stringLit_quoteBytes`: every rendered string literal is a `Tstring` denoting exactly
     its bytes, both readable and `\hh`-escaped;
   - `runAtom3_idSpelling`: every rendered non-empty identifier is a Core 3.0 `Tid`
     denoting exactly that name, plain or quoted.

   The empty identifier, which upstream spells `$""`, is outside the grammar.
   `readStringBody_escapeChars` and `readId_idSpelling` remain as read-back statements
   about this track's own checkers.
3. **Checked on complete modules: the Core 3.0 reading** (`Wat.Image`, `Wat.ModuleTests`).
   - **Soundness (proved):** `imageOf mode m` reads a rendering with the checked lexer
     `sexpWatFullExec? .core3`, and every reading is a derivation of `sexpWat .core3`
     (`Image.Thms.imageOf_sound`).
   - **Fixture results:**
     - every plain rendering has a reading;
     - stripping all hints changes the text but not the reading;
     - the wax-mode rendering of a module with an alias reads differently from the plain
       one: `(local $tmp (@type $int))` reads as `(local $tmp)`;
     - the reading of the `@string`/`@if` boundary module equals that of the module with
       those fields deleted.

   The checked lexer could not read annotations with nested groups or nested annotations.
   #7772 extends it; this branch carries its commits. #7772 proves that every reading the
   lexer gave before is unchanged (`sexpWatFullExec?_of_v0`) and pins the accepted and
   rejected annotation forms.

   **Scope.** This is a *lexical* relation: the rendering is a valid Core 3.0 token and
   bracket structure, and its strings and identifiers denote what was rendered. It does
   not show that the reading parses as a module, and it does not show which module it
   would be. Because annotations are whitespace in Core 3.0, it cannot recover the hints;
   it shows by design that they are absent. Whole-module parsing and metadata
   reconstruction rest on items 4 and 5 below: golden bytes, and external readers
   (`wax`, and `wasm-tools`, which rebuilds `branch_hint` but not the other hint
   sections). They are not proved here.
4. **Checked on complete modules: compiler output** (golden tests, not proofs).
   - `Wat.ModuleTests` holds four modules as `Text.Module` values: `text.wat`,
     `families.wat`, `module.wat`, and `boundary.wat` with its specialized and desugared
     forms. It checks their renderings in both modes and their bytes.
   - `tests/wax-full/text/modules.py` ties every expectation to `wax` v0.3.0, byte for byte
     (comment and blank lines dropped). That includes names, hints, `target_features`,
     import groups and `Declare_refs`.
   - `Wat.Tests` checks individual functions.
5. **Not proved: whole-module parsing and metadata reconstruction (external evidence only).** `modules.py` has `wasm-tools`
   1.262.0 read each plain rendering, validates it with explicit features, and compares
   the payload and custom sections with the reference binary. The payload agrees,
   up to implicit type numbering for `families`. `branch_hint` and `name` agree, except
   for one known `wasm-tools` defect with compact import groups. `wax` reads each
   wax-mode rendering back to the expected bytes.

## Field layout and the remaining text differences

`tests/wax-full/text/sweep.py` compares the production driver with the reference over the
pinned corpus:

```sh
lake build wax-full-lean
python3 -I tests/wax-full/text/sweep.py ~/.cache/silmaril-tools/wax-0.3.0/wax .lake/build/bin/wax-full-lean
```

The reference is `wax` v0.3.0 (`wax-linux-x86_64`, SHA-256
`b30db250acb3f50f38e46177120fe43de22a296fd263f8cef61681987dd7c9ed`, as fetched by
`tests/wax-full/harness.py fetch`); `wasm-tools` is not involved.

For each accepted case (199, with the case's own `-D`/`-X` arguments), the script compares
`wax-full-lean -f wat` with `wax -f wat --unfold`, and the same pair with `--desugar` on
both sides (398 renderings). **Before comparing, it drops comment lines and blank lines from
both outputs.** So "identical" below means identical after that normalization; it is not
raw byte equality of the two files.

| Driver built at | Identical after normalization | Equal with whitespace collapsed | Different |
| --- | --- | --- | --- |
| `e6e70a95` (main before #8112) | 269 | 84 | 45 |
| `74ba2c5b` (main with #8112) | 358 | 13 | 27 |

The script also compares a third rendering, the portable profile against the reference's
`--desugar`, the only one judged up to F1 (`same-up-to-F1`,
`whitespace-collapsed-up-to-F1`, from `tests/wax-full/text/portable.py`). Its results are
under *Portable WAT profile*.

The middle column (`whitespace-collapsed` in the script) compares `str.split()` of the two
outputs. That is not token equality: it also collapses whitespace inside string literals,
where it is significant.

The corpus (`tests/wax-full/cases`) is the same at both commits, and no accepted case was
reported unsupported.

Of the 129 differences at `e6e70a95`, 89 were layout only. Upstream breaks a module field
that does not fit its 78-column margin:
- the function signature goes on the next line, filled;
- `(local …)` declarations pack into lines;
- an import, a type definition or a long element segment puts its description, `(sub …)`
  list or items on the next line, with the closing parenthesis alone;
- an empty element segment keeps a space before `)`;
- a hinted instruction that does not fit after its annotation starts its own line;
- a named module without instruction bodies is one line when it fits.

#8112 makes the renderer do the same. Its fixture, `Wat.LayoutTests` on `layout.wax` (which
has no comments), is checked byte for byte, with no normalization, in all three modes.

The 40 that still differ at `74ba2c5b`:
- **@string/@char (17).** Upstream's Wax WAT prints instruction-level
  `(@string …)`/`(@char …)`. The production lowering emits only their expansion (see
  *Wax notations* below).
- **Source trivia (23).** Upstream prints source comments, and a comment before
  `#![module]` also breaks `(module $m` over two lines. One `--desugar` rendering
  (`hints-metadata/value-alias.wax`) breaks an expanded alias over several lines, from the
  same origin. The IR carries no trivia; trivia is a separate concern from the IR's
  notations.

## Wax notations: `(@string …)` and `(@char …)`

`Instr.sugar (w : R.TextOnly) (form : Sugar R.Idx) (expansion : List (Instr R))` is
upstream's text-only `String` and `Char`:
- `Spelling.text.TextOnly = Unit`, and `Spelling.binary.TextOnly = Empty`, so the node
  cannot exist in the binary instance.
- `Sugar` is `string (ty : Option ι) (parts : List (List UInt8))`, where `none` is the
  default string type, or `char (c : Char)`.
- `expansion` is what `--desugar` and binary output contain.

**The invariant.** `SugarExpand.check` accepts a node only in the following shape,
modelled on what the production lowering emits (`Lower/Body/Defs.lean` for characters,
`Lower/GC/Defs.lean` for string arrays):
- a character `c`: exactly `i32.const n`, `n` the decimal code point of `c`;
- a string: `k` decimal `i32.const`s, either the literal's bytes or its UTF-16 code units,
  then `array.new_fixed $t k`, with `$t` the form's type when it names one.

It is a shape check only. It does not compare the chosen encoding with `$t`'s element
width (`i8` or `i16`), and for `ty = none` it does not check that `$t` is the actual
default string type. The claim below is about the supplied expansion, so it needs no
more. **Agreement with the source literal — its inferred or default type, and the encoding
that type's width selects — is a lowering obligation, not a checked invariant.**

A hint on a character applies to its one instruction. A hint on a string is refused: its
expansion has several instructions, and none carries the hint without a choice the
reference does not make. Any other expansion is refused, including one holding a call,
`ref.func` or a conditional annotation, so a guard cannot hide in a notation.

**One expansion for every output.** `SugarExpand.expandChecked` checks, then replaces each
node by its expansion over the whole module. Plain WAT and the binary path
(`Resolve.module_`) both call it first, before declaring referenced functions, so they see
the same instructions; the instruction resolver has no rule for the node and refuses it.
Wax WAT runs the same check and prints `form`: `(@string $t? "…")` and `(@char "c")`.

So the claim is narrow: **for a checked module**, plain WAT and binary output are those of
the expansion alone. Nothing is claimed for other expansions; they are errors in all three
outputs.

`Wat.SugarTests` checks, on constructed IR:
- for five corpus cases, Wax WAT matches `--unfold`, and plain WAT and bytes equal both the
  reference's and those of the expansion alone;
- each malformed shape above (wrong count, bytes, type or literal form, an extra or
  foreign instruction, a bad character, nesting in a block or a global initializer, a
  hinted string) is refused by Wax WAT, plain WAT and binary;
- a hinted character gives the plain WAT and bytes of the hinted `i32.const`.

**Lowering interface (proposed, not yet adopted).** Where the lowering emits a string or
character today, it wraps the same instructions:
- `.sugar () (.string ty? [bytes]) expansion`;
- `.sugar () (.char c) [i32.const n]`.

`ty` is `none` exactly when the source used the default string type (upstream prints no
type then).

Adoption is a separate change, owned by the lowering lane. Since `check` does not verify
encoding or default type (see *The invariant*), that change needs its own round-trip
regressions: an `i8` and an `i16` string, and a default-typed and an explicitly typed
string, each through Wax WAT, plain WAT and binary against the reference.

## The `@string`/`@if` boundary

Instruction-level `String` and `Char` are `Instr.sugar` (see *Wax notations* above). An
unresolved statement-level `#[if]` is the instruction
`Instr.ifAnnotation (c : R.Cond) (thenBody : List (Instr R)) (elseBody : Option (List
(Instr R)))`, upstream's `If_annotation`. The condition type is a component of the spelling:
`Spelling.text.Cond = Text.Cond`, and `Spelling.binary.Cond = Empty`. So the constructor is
uninhabited in the binary instance, and nothing binary-side (encoder, decoder, `Bridge`,
`Validate`, `Fragment`) can meet one; their exhaustive proofs dismiss the case with
`Empty.elim`. Wax mode prints it compactly, as upstream does; plain mode and the resolver
reject it, as they reject `moduleIf`.

`Wat.CondTests` checks statement-level guards on **constructed target IR**, not on production
lowering: a guarded call, and a nested guard with no `-D`, partially specialized (`-D a`,
`-D b`) and fully resolved. `modules.py` item 11 ties every expectation to `wax`. With
`WAX_CANDIDATE=EXE` it also reports what a candidate compiler's production lowering gives on
the same configurations, in three modes:
- **Wax WAT**;
- **plain WAT**, which must be refused where a guard stays open and must equal the
  reference's where every guard is resolved;
- **binary**, refused in the same cases, otherwise equal to the reference's bytes.

`WAX_CANDIDATE_STRICT=1` enforces only the Wax-WAT verdicts; `WAX_CANDIDATE_STRICT=all`
enforces all three. A refusal counts only with the mode's diagnostic, which is the
reference's: `cannot be desugared to plain WebAssembly text` for plain output and
`cannot be emitted to the WebAssembly binary format` for binary output. A crash (signal),
an accepted run without its output file, or another failure is reported as such and fails
a strict run. The strict flag accepts only `1` or `all`; an explicitly empty value is an error, like any other value, and so is the strict flag without `WAX_CANDIDATE` (never a skip). `scripts/test_wax_text_modules.py` pins this classification with fake candidates, and runs in CI with the other helper tests. The
production lowering compared here is #8075's statement-level `#[if]`.

At the module level:

| Field | Wax mode | Plain mode | Resolver | Upstream | Survives `-D` specialization |
| --- | --- | --- | --- | --- | --- |
| `(@if c (@then …) (@else …))`, fields or instructions | printed as upstream prints it (compact layout inside the conditional) | rejected | rejected | `--desugar` and binary output refuse it without `-D` | no. Fully determined conditionals are removed; partially determined ones are simplified and remain. |
| `(@string $g "…")` | printed as upstream prints it | rejected | **rejected: gap** | `--desugar` turns it into an immutable `(ref $bytes)` global built by `array.new_fixed`; binary output compiles it | **yes**. Specialization does not touch it. |

So after specialization, `(@string …)` is the one extension that should still be accepted
and is not. It needs upstream's string-type interning: reuse the first
`(array (mut i8))`, or intern one, and use UTF-16 code units for an `i16` array. Until then,
the desugared form is accepted and compiles byte-identically to upstream's binary of the
source (`desugaredModule`).

A standard reader treats both extensions as annotations and drops them without an error.
Under the formal grammar the reading is that of the module without them. `wasm-tools`
then fails on `boundary.wat` only because `$main` calls `$log`, which the dropped
`(@if …)` defined.

```sh
# wax-linux-x86_64 of ocsigen/wax v0.3.0 (SHA-256 b30db250acb3f50f38e46177120fe43de22a296fd263f8cef61681987dd7c9ed,
# as in the release's SHA256SUMS); wasm-tools 1.262.0 x86_64-linux.
python3 -I tests/wax-full/text/modules.py WAX WASM_TOOLS Silmaril/Wasm/Wax/Full/Compile/Wat/ModuleTests.lean   # 1-8
python3 -I tests/wax-full/text/golden.py WAX WASM_TOOLS tests/wax-full/text/text.wat FEATURES   # per function
lake build --wfail Silmaril.Wasm.Wax.Full.Compile.Wat.ModuleTests Silmaril.Wasm.Wax.Full.Compile.Wat.Tests \
  Silmaril.Wasm.Wax.Full.Compile.Text.Escape.Thms Silmaril.Wasm.Wax.Full.Compile.Text.Resolve.Thms \
  Silmaril.Wasm.Wax.Full.Compile.Wat.Image.Thms Silmaril.Wasm.Wax.Full.Compile.Wat.Mnemonic.Thms
```

## Interfaces with other tracks

- **T8 (#7730): AST to `Text.Module`.** The entry point this track consumes is a total
  lowering of a whole typed Wax module to the published `Target.Text.Module`, for example
  `Lower.module_ : Full.Ast.Module → Typing → Except String Text.Module`. The pipelines
  are then:
  - `renderModule mode ∘ Lower.module_` for WAT;
  - `Binary.outputBytes ∘ Resolve.module_ opts ∘ Lower.module_` for binaries.

  The lowering does not need to:
  - run `Declare_refs`, which the resolver and plain mode apply;
  - normalize block types beyond `To_wasm.blocktype`;
  - number implicit types.

  It must keep:
  - explicit `(type $t)` uses as `(some $t, sig?)`, which `module_explicitTypeUse`
    guarantees reach the binary unchanged;
  - hints as `hinted` nodes.

  It must remove instruction-level `@string`, `@char` and `@if`. It may leave module-level
  `(@if …)` until specialization and `(@string …)` for wax mode.
- **Formal Core lexer and printer (owner of #7716/#7722).** The image relation uses
  `sexpWatFullExec?` / `sexpWat .core3` as they are on main, plus #7772, which accepts
  nested groups and nested annotations in annotation payloads. The binary readback
  (`decode?_eq_some_iff`) is the matching interface on the binary side.

  The next step for whole-module soundness on the Core 3.0 subset is:
  - the T7 bridge from `Target.Module` to `Silmaril.Wasm.Module`;
  - then a statement that the Core 3.0 text grammar (`Wasm.Text.Core.Modules`) relates
    the plain reading to the bridged module.

  That needs printer completeness on the printer's image, which #7716 lists as open.
- **T2 (shape).** No change to the published types is needed. An absent type use may be
  `(none, none)`.
- **T9 (differential harness).** It can reuse `modules.py`, `renumber_implicit` and
  `expand_imports`.

## Not done

- the folded layout;
- `@string` desugaring (upstream's string-type interning) and `@if` specialization;
- a whole-module WAT reader in Lean that inverts the renderer: the proved image covers
  tokens (strings and identifiers) and the lexical reading; module structure is
  checked on fixtures and by external readers;
- agreement with the certified `Tools.Print.printModule` on the Core 3.0 + SIMD subset
  (T7).
