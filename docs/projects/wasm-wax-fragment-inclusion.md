# Wax fragment inclusion: the Wax Core Fragment inside full Wax

The **Wax Core Fragment** ([wasm-wax.md](wasm-wax.md), namespace `Silmaril.Wasm.Wax`) is a
named subset of Wax 0.3.0 ([ocsigen/wax](https://github.com/ocsigen/wax) tag `v0.3.0`, commit
`a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`). Full Wax ([wasm-wax-full.md](wasm-wax-full.md),
namespace `Silmaril.Wasm.Wax.Full`) transcribes the whole parsed AST. This project relates
the two ASTs with executable maps and proves how they fit together. Neither development is changed.

| Module | Contents |
| --- | --- |
| `Silmaril.Wasm.Wax.Full.Fragment.Defs` | `embedModule`, `retractModule`, `normModule`, `spliceFree`, `inImageModule` |
| `Silmaril.Wasm.Wax.Full.Relocate.{Defs,Thms}` | `relocModule`, `SameUpToLoc` (from #7759) |
| `Silmaril.Wasm.Wax.Full.Fragment.Thms` | theorems, witnesses, `ParserSound`, `LoweringSound` |
| `Silmaril.Proofs.Wasm.Wax.Full.Fragment` | proofs: retraction after inclusion |
| `Silmaril.Proofs.Wasm.Wax.Full.FragmentImage` | proofs: the full-side image |
| `Silmaril.Proofs.Wasm.Wax.Full.FragmentParse` | proofs: parsed modules are in the domain |
| `Silmaril.Wasm.Wax.Full.Fragment.Parse.{Defs,Thms,Tests}` | parser commutation against `Full.parseString` |
| `Silmaril.Wasm.Wax.Full.Fragment.DecEq.{Defs,Thms}` | `DecidableEq` for the fragment AST |
| `Silmaril.Wasm.Wax.Full.Fragment.LowerScalar.{Defs,Thms}` | lowering commutation on the scalar subprofile |
| `Silmaril.Wasm.Wax.Full.Fragment.LowerScalar.Typing.{Defs,Thms}` | the full elaborator's synthesis invariant, typing agreement |

## API

```lean
namespace Silmaril.Wasm.Wax.Full.Fragment
def embedModule (l : Loc) : Wax.Module → Full.Module Loc          -- total inclusion
def retractModule : Full.Module Loc → Option Wax.Module            -- partial retraction
def normModule : Wax.Module → Wax.Module                           -- `do () {…}` ↦ `do {…}`
def spliceFree : Wax.Module → Bool                                 -- no struct field named `..`
def inImageModule : Full.Module Loc → Bool                         -- the image, on the full side
def relocModule (l : Loc) : Full.Module Loc → Full.Module Loc     -- every location becomes `l`
-- and per syntax class: embedInstr/retractInstr, embedValType/retractValType, …
```

## Theorems

Every theorem holds for every location `l`. The fragment-side hypotheses are stated exactly
as they appear in Lean:

- `retractModule_embedModule` (hypothesis `spliceFree m`):
  `retractModule (embedModule l m) = some (normModule m)`.
- `embedModule_normModule` (no hypothesis): `embedModule l (normModule m) = embedModule l m`.
- `embedModule_eq_iff` (hypotheses `spliceFree a` **and** `spliceFree b`): two modules have the
  same image iff they have the same normal form. `embedModule_injective_of_norm` (both
  `spliceFree` hypotheses, plus `normModule a = a` and `normModule b = b`) is the exact
  injection on normal forms.
- `normModule_normModule` (hypothesis `spliceFree m`): the normalization is idempotent.
- `spliceFree_of_parseString` and `spliceFree_of_parseBytes`: **every module the fragment
  parser accepts is splice-free.** The lexer emits an identifier token only when its first
  character is a letter or `_`, and struct type fields are named only by identifier tokens.
  So every `spliceFree` hypothesis above holds on parsed input, as in
  `retractModule_embedModule_of_parseString`.

The image, specified on the full side without running the retraction:

- `inImageModule_iff`: `inImageModule y ↔ ∃ m, spliceFree m ∧ relocModule l y = embedModule l m`.
  This is the image up to locations. `relocModule` replaces every location in the full AST
  (all constructors, not only the fragment's) with `l`.
- `range_embedModule_iff`: `(∃ m, spliceFree m ∧ embedModule l m = y) ↔ inImageModule y ∧
  relocModule l y = y`. This is the exact image at one location.
- `retractModule_isSome`: the retraction succeeds exactly when `inImageModule` holds.
  `relocModule_of_retractModule` and `spliceFree_of_retractModule` describe what it returns.
- `inImageModule_relocModule`: `inImageModule` does not depend on locations.
- The instruction-level versions are `retractInstr_embedInstr` and `embedInstr_normInstr`.

These give `retract ∘ embed = id` on normal forms. A future category of Wax subsets needs
exactly this identity law for its inclusions; no category is defined here.

## How each difference is handled

| Difference | Inclusion | Retraction |
| --- | --- | --- |
| Source locations (`Loc`, `Located`, `Instr.mk` info, `Attribute.span`) | the given `l` everywhere | ignored |
| Hints | `{}` | rejects any hint |
| Attribute guard `#[…, if(c)]` | `none` | rejects a guard |
| `exact` function import | `false` | rejects `true` |
| `descriptor`/`describes` | `none` | rejects either |
| Omitted block type | the empty function type, as upstream `blocktype` does | empty ↦ `none` |
| Block parameter names | unnamed, as upstream `block_param_type` does | rejects names |
| `br_table` default label | appended to the list, as upstream does | last element; rejects `[]` |
| Function label | `(label, body)` pair | split |
| Sugar (`while`, `x op= e`, `{x}` punning, `_ = e`) and value-type aliases | same constructor, not expanded | same constructor |
| Literal spelling (`int`, `float`, string bytes) | kept as written | kept |
| Struct field named `..` | outside the domain (`spliceFree`) | rejects splices |
| Constructors outside the fragment (memories, tables, tags, exceptions, SIMD, stack switching, `match`, `dispatch`, paths, labelled arguments, descriptors, conditional compilation) | not in the image | `none` |

Witnesses in `Thms.lean` check each rejection. One, `embed_block_omitted_eq_empty` with
`block_omitted_ne_empty`, shows the one place where the inclusion is not injective.

## Explicit `()` block type: incompatibility and fix

The fragment AST distinguishes `do { … }` (`none`) from `do () { … }` (`some ⟨[], []⟩`).
Upstream does not: `parser.mly` line 474 maps an omitted block type to the empty function type,
and `typing.ml` infers results whenever they are empty. The fragment elaborator declares no
results for `()`. As a result, `fn f() -> i32 { do () { 1 } }` is accepted by the `wax` 0.3.0
release binary, with output byte-identical to `do { 1 }`, and rejected by `wax-lean`.
`normModule` is the identification that upstream makes. Lowering statements therefore use
`Wax.lower (normModule m)`. The mismatch was reported on #7679 and fixed in #7764 (merged): `desugar` now applies the same
`normBlockType` identification. Against that implementation:
- `lower_normModule` proves `Wax.lower (normModule m) = Wax.lower m`;
- `lowerValid_normModule` proves the same for the validated lowering behind `toWasm`/`toWat`.

Both assume `fieldAttrsPlain`: every attribute value is absent or a literal. `normModule` also
normalizes instructions inside attribute values, which `desugar` leaves alone, and the lowering
reads those values only as string literals.

## Parser commutation

Three kinds of result, kept apart:

### 1. Universal, proved: the fragment as a projection of the full parser

`parseViaFull s` runs `Full.parseString` (#7751) and then `retractModule`. This makes the
fragment a certified projection of a single parser, and these hold **for every source**:
- `parseViaFull_commutes`: on success the full parse retracts to the result. After location
  erasure it is the inclusion of the result, and the result is splice-free.
- `parseViaFull_ok_iff`: the projection accepts exactly the full parses in the image
  (`inImageModule`).

`parseBytesViaFull` is the byte form. `parseBytesViaFull s.toUTF8 = parseViaFull s`.

### 2. Universal, stated but not proved: the legacy fragment parser

`ParserSound Full.parseString` states that the legacy fragment parser `Wax.parseString` (#7679)
commutes with the full parser on every source. `parserSound_iff` shows it equals
`∀ s, ParserAgreesOn s`:
- `ParserAgreesOn s`: `Wax.parseString s = .ok m → ∃ y, Full.parseString s = .ok y ∧
  retractModule y = some (normModule m)`. Its source domain is exactly what the legacy parser
  accepts.
- `ParserCompleteOn s` is the converse. **Explicit restriction: it needs ASCII identifiers.**

A general proof would have to relate two independent recursive-descent parsers, with different
lexers and fuel schemes. The projection in (1) is the alternative: use `parseViaFull` as the
fragment's front end, and keep the legacy parser as a differential oracle.

**Byte vs UTF-8 domain.** `ParserAgreesOnBytes b` is the byte statement (`Wax.parseBytes`,
`Full.parseBytes`). `parserAgreesOnBytes_iff`: on valid UTF-8 it is the string statement at the
decoding. `parserAgreesOnBytes_of_invalid`: other bytes are outside the fragment's domain.

### 3. Per source and per corpus: checked instances and findings

These are evidence, not universal statements.
- `checkParserAgrees` and `checkParserComplete` are proved sound (`checkParserAgrees_sound`,
  `checkParserComplete_sound`), so each passing source is a proved instance.
- `parseViaFull_of_check`: where the checker passes, the legacy parser equals the projection,
  up to `normModule`.
- `Fragment.Parse.Tests` checks the 14 `tests/wax/valid` programs this way, plus the non-ASCII
  exception.

An offline run over 834 files gave:

| Corpus | Files | Fragment accepts | `ParserAgreesOn` fails | `ParserCompleteOn` fails |
| --- | --- | --- | --- | --- |
| `tests/wax` (valid and invalid) | 30 (3 not UTF-8) | 21 | 0 | 0 |
| `tests/wax-full/cases` (#7697) | 410 (10 not UTF-8) | 171 | 0 | 1 (non-ASCII identifiers) |
| upstream `.wax` files at `v0.3.0` | 394 | 166 | 0 | 1 (non-ASCII identifiers) |

On all 358 accepted sources, `parseViaFull s = .ok (normModule m)`. The 13 files that are not
UTF-8 were skipped: the string statement does not apply, and both byte front ends reject them.

## Lowering commutation (pending)

**Interface** (`Fragment.Lower`), against #7730 at `8964eb77`:
- **Observation:** the repository's Core `Silmaril.Wasm.Module`.
  - Fragment: `Wax.lower`, or `Wax.lowerValid`.
  - Full: `Lower.lowerModule`, then the T3 resolver (#7744), then `Bridge.toCoreModule`
    (#7760). The `Layout` (name section, import grouping, priorities) is dropped.
- `LowerAgreesOn fullLower m` and `LowerValidAgreesOn` are per-module commutation, for every
  full AST that retracts to `m`, whatever its locations. `LowerAgreesOn.valid` derives the
  validated form.
  - `loweringSound_iff`: `LoweringSound fullLower ↔ ∀ m, LowerAgreesOn fullLower m`.
- **Confirmed by #7730** ([comment](https://github.com/hiloopai/silmaril-lean/pull/7730#issuecomment-7435663697)):
  - `Lower.lowerModule (m : Module Loc) (opts : ModuleOptions := {}) : Except String Text.Module`
    is stable. A change will be announced on #7730 with a compatibility alias.
  - The default options flatten import blocks (`compactImports := false`). Fragment modules
    declare no `#![feature]`, so they get no feature annotations. The default `Encoding` is left
    to the resolver.
  - Lane locations for the proofs:
    - numeric and locals: `Elab.Body`, `Elab.Methods`, `Lower.Body`, `Lower.Methods`;
    - control: `Elab.Control`, `Lower.Control`;
    - calls: the interim `Elab.DirectCall`/`Lower.DirectCall`, until the calls lane (#7746)
      replaces them. A proof over calls must therefore go through the registry's
      `config`/`lanes`, not through a specific calls module.
- **Common supported profile:** `inProfileModule`. It requires bodies in #7730's numeric,
  locals, control and calls lanes, and excludes GC, strings, tail calls and `br_table`. On the
  corpora above, 238 of the 358 fragment-accepted modules are in the profile, and 106 of those
  lower and validate in the fragment.

**Status:**
- `LoweringSound`/`LowerAgreesOn` are definitions, and no theorem assumes them.
- No commutation is proved yet. #7730 produces `Target.Text.Module`, which can be compared with
  Core only after the T3 resolver (#7744) is wired.
- Once it is, the plan is: first per-module checkers over the profile corpus (proved sound like
  the parser checkers), then proofs lane by lane, starting with the numeric and locals lanes.

`lower_normModule` (above) is the fragment-internal law that the lowering ignores `normModule`.

## From per-source checks to universal lowering commutation

### The gap

`checkSourceLower_sound` (#7846) states, for one source `s` on which the checker returned `true`:

```
Wax.parseString s = .ok m → Wax.lowerValid m = .ok w →
  ∃ y, Full.parseString s = .ok y ∧ retractModule y = some (normModule m) ∧ fullLowerCore y = .ok w
```

The universal target, `LowerValidAgreesOn fullLowerCore m` for every `m` in a profile, is

```
∀ y, retractModule y = some m → Wax.lowerValid m = .ok w → fullLowerCore y = .ok w
```

They differ in four ways:
1. **Quantification.** The checker covers one source whose run it decided. The universal
   statement covers every module of the profile and every full AST that retracts to it, with
   any locations, not only the parsed one.
2. **Opacity.** It could not be proved at all: the full elaborator and lowering dispatchers
   were `partial`, and so opaque to proofs. #7937 makes them total functions of explicit fuel
   (`Elab.elabAt`, `Lower.lowerAt`). Each is one step taking the recursion as a parameter, and
   behaviour is unchanged.
3. **Stages.** `fullLowerCore` is `Lower.lowerModule` (typing, then lowering), `Resolve.module_`
   and `Bridge.toCoreModule`. The fragment is `Elab.lowerCore` plus validation. A universal
   proof must relate the stages: instruction selection, expression lowering, the typing of
   the full elaborator, function and module assembly (index spaces, locals, types, exports),
   and resolution.
4. **Comparison.** The checker compares through the certified encoder. The universal statement
   needs equality of Core modules, derived from the stage lemmas.

### Proved now: the scalar subprofile (`Fragment.LowerScalar`, stacked on #7937)

- **Instruction selection, every case** (`binop_commutes`, `plainCast_commutes`,
  `signedCast_commutes`, `valType_commutes`): the fragment's operator, cast and type tables
  agree with the full tables followed by `Resolve.plain` and the bridge, including on what
  they reject.
- **Expressions** (`scalarCode`): reads of scalar locals, binary operators on equal scalar
  operand types, `!` on integers, `-` on non-literal operands. Both dispatchers are shown to
  produce the specified Core code, by induction on fuel:
  - `fragment_value_scalar` covers `Elab.value`;
  - `full_lowerAt_scalar` covers `Lower.lowerAt`, with any lanes;
  - `scalar_lowering_commutes` combines them at the production fuel.

  The hypotheses are input-side only: `VarsAgree` and `LocalsAgree` for the local
  environments, `TypedAs` (the full typed tree gives each node the expression's scalar type),
  and nesting depth below the fuel. Neither output equality nor a checker's verdict is
  assumed.

### Exclusions of the scalar subprofile
- **Literals.** The fragment's flexible-literal inference is not yet related to the full
  elaborator's literal cells. The encoding agreement is in progress in #7968.
- **Casts in expressions.** The tables are proved, but the full dispatcher offers casts to the
  lanes first, and the full lowering fuses `(e as i32) as i64_s` (with `e : i64`) into
  `i64.extend32_s`.
  - Upstream `wax` 0.3.0 does the same fusion.
  - The fragment used to emit `i32.wrap_i64` then `i64.extend_i32_s`. That divergence was
    reported on #7764 and fixed by the fragment owner in #7953.
  - Casts stay excluded until the lane-decline hypothesis and the fused case are proved.
- **Assignments and statements:** `set`, `tee`, `let` (local allocation), blocks, control flow
  and calls.
- **Globals,** reference types, the GC lane, strings and tail calls.

### Proved next: typing agreement from the production elaborator (`Fragment.LowerScalar.Typing`)

- **Union-find store** (`store_make_get_old`, `store_make_get_new`, `store_merge_get`): these
  hold for every `Elab.Store`, with no well-formedness hypothesis. A pigeonhole argument on the
  walk shows `find` always reaches a root within the store's size.
- **Synthesis invariant** (`elabAt_scalar_settled`): for a scalar expression `e` and a scope
  satisfying `EnvOk`, `Elab.elabAt` on `embedInstr l e` returns a `Settled` tree and changes only
  the store.
  - Every node carries one cell settled at its scalar type.
  - The resulting store frames the old one: no settled cell changes type.
  - The proof follows the real `typeBinOp`, `checkNum`, `checkInt`, `checkFloat` and
    `typeUnOp` on settled cells, including their class merges.
- `settled_typedAs` turns that tree into `TypedAs` at the resulting store.
- `scalar_elab_lowering_commutes` composes this with #7949: the fragment's code equals the
  resolved code of full elaboration followed by full lowering. Typing agreement is no longer a
  hypothesis.

### Proved next: later statements keep settled cells (`Fragment.LowerScalar.Sequence`)

- **Sequencing frame lemma** (`seqWith_frame`): the production statement sequencer
  `Elab.seqWith` frames the store whenever each of its statements does (`Keeps (FrameKeep P)`,
  and in check position each trailing check).
  - `P` is any scope invariant that ignores the fields the sequencer saves and restores and
    survives framing, such as `EnvOk Γ`.
  - The proof unfolds the real `seqWith`: its loop, its holes and block parameters, the `fresh`
    cells it makes for them, and the restoration of locals and initialization.
- `elabAt_scalar_keeps`: a scalar statement (`ScalarStmt`) keeps `FrameKeep (EnvOk Γ)`.
- `elabSeqWith_scalar_frame`: a sequence of scalar statements, elaborated by
  `Elab.elabSeqWith`, frames the store.
- `settled_after_seq`: elaborate `e`, then later scalar statements, with the production
  elaborator. `e`'s tree is still `Settled`, and so `TypedAs`, at the final store.

**Counterexample: the frame is not universal.** For a reference local `x` of an `eq` subtype,
`x == null` reaches the GC lane's `Elab.refEq?`. That merges `x`'s settled cell with the `null`
cell at `.null`, so the cell no longer holds a value type. So the frame is a hypothesis on each
statement, discharged for scalar statements. It is not a theorem about every statement.

### Proved next: the local environments at function entry (`Fragment.LowerScalar.Entry`)

For scalar parameters `ps`, `paramsΓ ps` maps each name to its parameter's position and type,
taking the last parameter if a name repeats.
- **Full elaborator.** `elabFuncWith_eq` splits `Elab.elabFuncWith` definitionally into
  parameter binding and the rest. `elab_run_entry` restates `Elab.run` on a function with
  scalar parameters as elaborating it with none, starting from `paramState ps`.
  `envOk_entry` proves `EnvOk (paramsΓ ps) (paramState ps)`.
- **Fragment.** `varsAgree_entry`: the parameter variables that the fragment's module
  elaborator builds (`fragParamVars`) satisfy `VarsAgree`.
- **Lowering and resolution.** `lowerFuncWith_eq`: `Lower.lowerFuncWith` lowers the body from
  `lowerEntry`. `localsAgree_entry`: for distinct parameter names that are not reserved,
  `lowerEntry` and the resolver's local space satisfy `LocalsAgree`. That space is the
  parameter ids of the emitted type use (`funcType_paramIds`), then the allocated locals.

**Counterexample: repeated parameter names.** Take `fn f(x: i32, x: i32) -> i32 { x }`.
- **Upstream Wax v0.3.0** (the pinned release binary, SHA-256 `b30db250…7c9ed`) rejects it with
  `Several parameters have the same name 'x'`. No binding is selected.
- **The full pipeline** also rejects it, but only in resolution, with `unknown local $x_2`.
  `lowerFuncWith` renames the repeated parameter with `Namespace.add`, while the type use it
  emits keeps the source names (`Lower.funcType`).
- **The fragment compiler** accepts it, binding the last parameter. That is outside upstream's
  language.

The comparison is on #7861 for the lowering owner, and the production fix is tracked in #8013;
it should follow upstream. `LocalsAgree` keeps its premise that parameter names are distinct and
not reserved. Upstream's parser and the full parser both reject `on` as a parameter name.

### Proved next: check position (`Fragment.LowerScalar.Checked`)

- `checkWith_numeric`: checking a cell settled at a scalar type, against any expected type,
  only reads the state.
- `elabCheckedAt_scalar_keeps`: in check position (`Elab.elabCheckedAt`), a scalar statement
  keeps `EnvOk` and frames the store, if each lane's check mode does.
- `configWith_checked_keeps`: for the production configuration, all three check modes (control,
  gc, handlers) decline scalar statements. The gc check mode does so through its total syntactic
  guard `GC.constructForm` (`gc_elabChecked_none`), before the partial `GC.construct?`.
  An earlier version (#8023) assumed this as the hypothesis `GCCheckDeclines`; the hypothesis
  is now removed.
- `elabSeqAt_scalar_frame`: so a sequence of scalar statements frames the store also when its
  trailing statement is checked against a single result, as in a function body.

### Proved next: scalar function bodies (`Fragment.LowerScalar.Body`)

- `funcBody_body`: whenever the production `funcBody` succeeds, it elaborated the body's
  statement sequence from a state that keeps the scope invariant and frames the entry store.
  The steps before it are covered: the result cells, `returns`, and the body label.
- `elabFunc_scalar_body`: take `Elab.run` of a production function (`Elab.configWith`) with
  scalar parameters and scalar statements. The body's statement sequence runs from a state
  satisfying `EnvOk (paramsΓ ps)`, and the parameters' settled types survive to its end.
- The final check of the body's values against the results is covered by the next section.

### Proved next: the full scalar sequencing law (`Fragment.LowerScalar.Function`)

A function body relates to its source expressions by `List.Forall₂ (StmtOf Γ) body es`.
- `countHoles_scalar`: a scalar statement has no holes (by `holeEvents_eq`), so `seqWith`'s
  hole and block-parameter paths are not taken.
- `elabChecked_scalar_settled`: in check position, with the production configuration, a scalar
  statement elaborates to the same `Settled` tree as in synthesis.
- `seqAt_scalar_settled`, **the sequencing law**: `elabSeqAt` returns the statements' trees in
  order, each `Settled` for its source expression at the final store. The stack is exactly
  their result cells, the end is reachable, and the store is framed.
- `checkValues_settled`: the function's final check of values against result cells only reads
  the state.
- `elabFunc_scalar` and `elabFunc_scalar_typedAs`: `Elab.run` of a production function with
  scalar parameters and statements returns trees that are `Settled` (so `TypedAs`) in order, at
  a store that frames the parameters' entry store.

### Proved next: lowering commutation for scalar functions (`Fragment.LowerScalar.FunctionLowering`)

- `frag_stmts_scalar`: the fragment's `Wax.Elab.stmts` on scalar statements emits their codes
  concatenated.
- `lower_body_scalar`: the full lowering of typing-agreeing trees, from a state satisfying
  `LocalsAgree`, emits code that resolves to that concatenation.
- `scalar_function_lowering_commutes`: for a function with scalar parameters and statements,
  the fragment's body code equals the resolved code of the production full elaborator
  (`elabFunc_scalar`) followed by the full lowering from `lowerEntry`, the state
  `Lower.lowerFuncWith` uses.
- `paramNames_nodup_of_check`: distinct parameter names follow from #8031's
  `Lower.Check.checkUniqueParams`, which `Lower.lowerModule` runs on every signature. Unreserved
  names remain a hypothesis.
- Explicit hypotheses:
  - the fuel bounds on both sides;
  - that the full elaboration succeeds;
  - the resolver's local space for the function.

### Proved next: scalar `set` statements (`Fragment.LowerScalar.Set`)

`x = v`, for a scalar local `x` at index `i` and type `k` and a scalar expression `v` of type `k`:
- `elab_set_scalar`: in synthesis, the production elaborator returns a `set` node over a
  `Settled` value tree, with no result cells. Only the store, which is framed, and `uninit`
  change. `envOk_erase` shows that `EnvOk` is kept.
- `frag_stmt_set`: the fragment emits the value's code, then `local.set i`.
- `lower_set`: the full lowering emits the value's code, then `local.set` of the local's Wasm
  name, which resolves to `i`.
- `scalar_set_commutes`: the three combined, for one statement.

A trailing `set` is never checked against a result, because `classifyTrailing` is `false`.

### Next proof obligations
1. **Frame for more statements.** Discharge `Keeps (FrameKeep P)` for each further statement
   form: literal settling, `let`/`set`/`tee`, and block joins. Check position is done for
   scalar statements, with no hypothesis on the gc lane. Reference statements need a weaker
   frame, by the counterexample above.
   For scalar statements, the relation of `seqWith`'s result list to the statements and the
   function's final `checkValues` are now proved (`seqAt_scalar_settled`, `elabFunc_scalar`).
2. **Locals.** Entry and the function prelude are done for scalar parameters. Remaining:
   - relate the elaborator's and the lowering's parameter lists (`funcSigOf`);
   - `set` is done for one statement (`scalar_set_commutes`). Still needed: sequences that mix
     expression statements and `set`, and the function-level result over them;
   - `tee` (an expression), then `let`, with allocation order;
   - repeated parameter names: rejected by #8031, as upstream does. `paramNames_nodup_of_check`
     turns that check into the distinct-name premise.
3. **Literals.** The encoding layer is #7968 (fragment owner): `int_agrees`, `neg_int_agrees`,
   `float_agrees`. Still needed: literal typing (flexible literals and the elaborator's literal
   cells), and adding literal nodes to `scalarCode`, `Settled` and both dispatcher proofs.
4. **Casts in expressions.** The fragment now fuses `(e as i32) as i64_s` as upstream does
   (#7953). Still needed: a lane-decline hypothesis for the full dispatcher's cast offer, and the
   fused case.
5. **Statements and control** (blocks, `if`, `loop`, `br`, `return`), then calls.
6. **Module assembly, resolution and the bridge,** giving `LowerValidAgreesOn` on the profile.
   Function bodies commute for scalar functions (`scalar_function_lowering_commutes`). The
   remaining links to the module are:
   - `Lower.lowerModule` calling `elabFuncWith` and `lowerFuncWith` per function;
   - the fragment's module elaborator calling `stmts`;
   - the resolver's local space for the emitted function (`hloc`).

The separate legacy-parser proof (universal `ParserSound` for `Wax.parseString`) is independent
of these, and can follow.

## Not yet done

- **The legacy parser law (2) is checked per source, not proved.** The projection (1) is the
  proposed general route.
- **Lowering commutation is not proved.** It waits on the T3 resolver (#7744).
- **AST contract v2 (#7763)** is followed: import module names are bytes, embedded as UTF-8
  (`moduleBytes`) and retracted only when valid UTF-8 (`moduleText`), as the fragment parser
  requires.
- `lower_normModule` assumes plain attribute values.

## Checks

```sh
lake build --wfail Silmaril.Wasm.Wax.Full.Fragment.Thms
lake build --wfail Silmaril.Wasm.Wax.Full.Fragment.LowerScalar.Sequence.Thms
lake build --wfail Silmaril.Wasm.Wax.Full.Fragment.LowerScalar.Entry.Thms
lake build --wfail Silmaril.Wasm.Wax.Full.Fragment.LowerScalar.Checked.Thms
lake build --wfail Silmaril.Wasm.Wax.Full.Fragment.LowerScalar.Body.Thms
lake build --wfail Silmaril.Wasm.Wax.Full.Fragment.LowerScalar.Function.Thms
lake build --wfail Silmaril.Wasm.Wax.Full.Fragment.LowerScalar.FunctionLowering.Thms
lake build --wfail Silmaril.Wasm.Wax.Full.Fragment.LowerScalar.Set.Thms
bash scripts/check-layout.sh
```
