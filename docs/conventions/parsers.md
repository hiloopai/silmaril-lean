# Parsers, Grammars, Tokenizers, and Canonical Relationships

Back to [Silmaril Conventions](README.md).

## 1. Scope and status

This convention governs how to specify, build, and relate recognizers, grammars, tokenizers,
scanners, prefix parsers, and full-input readers in Silmaril.

- **Core principle:** Silmaril deliberately maintains **multiple parser and grammar styles** — they
  do **not** collapse into one universal type. A declarative byte language, an ambiguous CFG, a
  zero-copy binary cursor parser, a nondeterministic prefix list parser, a lossless CST text
  reader, and a table-driven LR push parser carry genuinely different contracts around remainder
  handling, progress, ambiguity, trivia, and error policy.
- **Out of scope here:** standard-by-standard format coverage lives in
  [`docs/formats/languages.md`](../formats/languages.md) and
  [`docs/projects/formats/format-languages.md`](../projects/formats/format-languages.md); Wasm/WIT acceptor
  interpretations live in [`docs/projects/wasm/accepted-inputs.md`](../projects/wasm/accepted-inputs.md) and
  [`docs/accept.md`](../accept.md).
- **Provenance:** Every adapter, precondition, theorem, and counterexample cited below is
  kernel-checked on merged `main` unless explicitly flagged in Section 6.

For ASTs represented by ordered structural events, see the
[event codec laws and worked example](../formats/event-streams.md).

## 2. Recommended default

Choose by **what you are specifying or executing** — never treat an executable parser as its own
specification without an explicit soundness/completeness theorem:

1. **Specification of valid byte inputs (no AST needed):** a Mathlib `Language UInt8`
   (`Silmaril.Formats.Accept.ByteLang`,
   [`Silmaril/Formats/Accept/Defs.lean`](../../Silmaril/Formats/Accept/Defs.lean)) paired with a
   proved decision procedure (`Silmaril.Accept.Decides`,
   [`docs/accept.md`](../accept.md)). For declarative context-free syntax (including left recursion
   and nondeterministic alternatives), use `Silmaril.Formats.Grammar.Ebnf.System` / `Cfg`
   ([`Silmaril/Formats/Grammar/Defs.lean`](../../Silmaril/Formats/Grammar/Defs.lean)).
2. **Specification of bytes ↔ CST ↔ tokens ↔ AST & prettyprinters:**
   `Silmaril.Formats.SyntaxRel`
   ([`Silmaril/Formats/SyntaxRel/Defs.lean`](../../Silmaril/Formats/SyntaxRel/Defs.lean),
   [`Thms.lean`](../../Silmaril/Formats/SyntaxRel/Thms.lean)) layered over
   `Silmaril.Formats.Tokenization` (`Family`, `lift`, `Postfix`,
   [`Silmaril/Formats/Tokenization/Defs.lean`](../../Silmaril/Formats/Tokenization/Defs.lean)); or
   `Silmaril.EncRel` ([`Silmaril/Encoding/Relation.lean`](../../Silmaril/Encoding/Relation.lean),
   [`Codec.lean`](../../Silmaril/Encoding/Codec.lean)) for carrier-parametric value codecs.
3. **Executable binary wire/section parsing (fast, in-place `ByteArray`):**
   `Silmaril.Parse.ByteParse`
   ([`Silmaril/Parse/ByteParse/Defs.lean`](../../Silmaril/Parse/ByteParse/Defs.lean),
   [`Thms.lean`](../../Silmaril/Parse/ByteParse/Thms.lean)) using paired `Grammar α` / `GrammarE α`
   and the `grammar_lawful` tactic.
4. **Executable text formats with UTF-8 + lexer + parser + lossless CST:** stage the reader and
   prove each stage against a declarative grammar, following the 5-layer pattern of
   `Silmaril.Formats.JsonWire`
   ([`Silmaril/Formats/JsonWire/Defs.lean`](../../Silmaril/Formats/JsonWire/Defs.lean),
   [`Grammar/Thms.lean`](../../Silmaril/Formats/JsonWire/Grammar/Thms.lean),
   [`Thms.lean`](../../Silmaril/Formats/JsonWire/Thms.lean)) or the progress-guarded lexer +
   inductive phrase grammar pattern of `Silmaril.Formats.SExpReader`
   ([`Silmaril/Formats/SExp/Reader/Defs.lean`](../../Silmaril/Formats/SExp/Reader/Defs.lean),
   [`Thms.lean`](../../Silmaril/Formats/SExp/Reader/Thms.lean)).

For a function bag whose entries implement byte-prefix specs, see the
[keyed Hoare contracts and worked grammar proof](../ssa/hoare-bundles.md).

## 3. Decision matrix (parser styles and when to choose which)

| Style | Real Silmaril API | Header import | Input / output contract | When to choose it |
| --- | --- | --- | --- | --- |
| **Byte-language recognizer & verdict spec** | `ByteLang`, `Accept.Decides`, `acceptsSome`/`neverRejects`/`acceptsSafely` | `Silmaril.Formats.Accept.Defs`, `Silmaril.Semantics.Accept.Defs` | `Set (List UInt8)` / `Bool` checker / nondeterministic runner | Validity specs, subset lattices, bounded completeness, Wasm/component acceptors. |
| **Declarative CFG / EBNF grammar** | `Grammar.Ebnf.Derives`, `System`, `Cfg.Accepts` | `Silmaril.Formats.Grammar.Thms` | Inductive derivation `Expr T N → List T → Prop` | Unbiased syntax specs (nullable, left-recursive, ambiguous); no parsing strategy baked in. |
| **Relational syntax / codec spec** | `SyntaxRel.{Abstract,Yield,Spell,Render,Recognize,Lowering}`, `EncRel` | `Silmaril.Formats.SyntaxRel.Thms`, `Silmaril.Encoding.Codec` | Relations over `Bytes`, `CST`, `Token`, `AST` | Separating CST vs. AST ambiguity, proving parser soundness/completeness and printer policies. |
| **Token family & prefix consumer** | `Tokenization.{Family,lift,Postfix,Count,consumeLiteral,consumeList}` | `Silmaril.Formats.Tokenization.Thms` | `Token → List UInt8 → Option (List UInt8)` vs. `Postfix` | Specifying token spellings, prefix consumption, and literal encoder alignment. |
| **Nondeterministic / stateful prefix parser** | `Tokenization.Parser`, `StateParser`, `TokenListRel` | `Silmaril.Formats.Tokenization.MonadicThms`, `StatefulRelThms` | `List UInt8 → List (α × List UInt8)` (ordered, duplicates kept) | Composing prefix consumers monadically (`LawfulMonad`) or tracking ambiguity/state without collapsing to `Option`. |
| **Ordered `Option` byte-prefix combinators** | `Grammar.Prefix.{Parser,Spec,Models,observe}` | `Silmaril.Formats.Grammar.Prefix.Thms` | `PrefixParser Option α` (`List UInt8 → Option (α × List UInt8)`); positionless failure | Ordered first-match byte-prefix combinators (`literal`, `satisfy`, `oneOf`, `noneOf`, `take`, `bind`, `orElse`, `many`) with exact `Models` specs and suffix-checked `observe`. |
| **Typed byte-trie vocabulary & relational segmentation** | `Tokenization.Vocabulary.{Catalog,Compiled,Piece}` | `Silmaril.Formats.Tokenization.Vocabulary.Thms`, `Silmaril.Formats.Tokenization.Vocabulary.Parse.Thms` | Two checked `ByteTrie` namespaces (`.ordinary`/`.special`) + relational `Compiled.Parse` | Sparse checked ID catalogs with exact full-key byte lookup (`lookup?`, `lookupBytesLike?`) and policy-free relational byte segmentation over nonempty ordinary spellings. |
| **Executable binary cursor/window parser** | `ByteParse.{Parser,Grammar,GrammarE}` | `Silmaril.Parse.ByteParse.Thms` | `ByteArray → (stop pos : Nat) → Res α` | Fast, zero-copy binary decoders with sized sub-windows (`sized`), LEB128, tagged unions, and `grammar_lawful`. |
| **Staged full-input text reader (+ CST)** | `JsonWire.{parse?,parseCst?,Concrete}`, `JsonDemo.parse`, `SExpReader.{read,readPrefix}` | `Silmaril.Formats.JsonWire.Thms`, `JsonDemo.Defs`, `SExp.Reader.Thms` | Whole `Bytes` / `List UInt8` / lexer state `σ` → `Option`/`Except` AST or certified `Concrete` CST | Text formats where UTF-8 validation, lexical delimiters, trivia/spans, and whole-input EOI checks must be proved end to end. |
| **Dictionary literal scanner** | `Tokenization.Literal.Scanner.{scanBy,scanChars,scanBytes}` | `Silmaril.Formats.Tokenization.Literal.Scanner.Thms` | `CharTrie`/`ByteTrie` + `List Char`/`Bytes` → lossless `List (Token _ τ)` | Lossless keyword/punctuation scanning with longest-prefix punctuation probes, query traces, and optional whitespace filtering. |
| **Table-driven LR/LALR push parser** | `Formats.Lemon.Semantics.{Policy,Tree}` + `Runtime` | `Silmaril.Formats.Lemon.Semantics.Defs` | Committed action/goto table + token stream → `Tree` with fold erasure | Modeling generated LR/LALR tables (such as SQLite's Lemon parser) with explicit no-recovery semantics. |

## 4. Canonical relationships, invariants, and laws

Silmaril connects styles **only where the hypotheses actually hold**, and records counterexamples
where naive equivalences fail.

### 4.1 Proved canonical adapters on `main`

- **Postfix ↔ ConsumedPrefix ↔ Count**
  ([`Silmaril/Formats/Tokenization/Thms.lean`](../../Silmaril/Formats/Tokenization/Thms.lean)):
  - `postfix_iff_count`: `Postfix P input rest ↔ Count P input (input.length - rest.length) ∧ input.drop (input.length - rest.length) = rest`.
  - `consumedPrefix_iff_count`: `ConsumedPrefix P input spelling ↔ Count P input spelling.length ∧ input.take spelling.length = spelling`.
  - `count_iff_postfix`: requires explicit in-bounds `n ≤ input.length` (`Count P input n ↔ Postfix P input (input.drop n)`).
- **`Option` prefix consumer ↔ Nondeterministic `Tokenization.Parser` ↔ `TokenListRel`**
  ([`MonadicThms.lean`](../../Silmaril/Formats/Tokenization/MonadicThms.lean),
  [`StatefulRelThms.lean`](../../Silmaril/Formats/Tokenization/StatefulRelThms.lean)):
  - `Parser.tokenOfConsume` lifts `consume : Token → Bytes → Option Bytes` into `Parser Token` with
    `mem_tokenOfConsume_iff`, `tokenOfConsume_sound`, `tokenOfConsume_complete`.
  - `Parser.tokenList` lifts sequentially (`tokenList_append`, `tokenList_sound`, `tokenList_complete`),
    and `tokenListRel_iff_mem_tokenListUpdate` / `tokenListRel_iff_mem_tokenList` bridge the
    Prop-level inductive relation `TokenListRel` to executable `StateParser` membership.
- **`Tokenization.Family` ↔ `Grammar.Prefix.Spec` and `observe`**
  ([`Silmaril/Formats/Grammar/Prefix/Defs.lean`](../../Silmaril/Formats/Grammar/Prefix/Defs.lean),
  [`Thms.lean`](../../Silmaril/Formats/Grammar/Prefix/Thms.lean)):
  `Spec.ofPrefix` lifts any `Tokenization.Family` via `Postfix` into `Grammar.Prefix.Spec`;
  `literal_models`, `satisfy_models`, `oneOf_models`, `noneOf_models`, `take_models`, `bind_models`,
  `orElse_models`, and `many_models` establish exact `Models` correspondence; `observe_iff`
  certifies that `observe p input = some result` checks `input.drop stop = rest` (rejecting
  fabricated remainders) and witnesses an exact split `input = consumed ++ result.rest` at
  `result.stop = consumed.length`.
- **Typed byte-trie vocabulary ↔ `Tokenization.Family` / `BytesLike` / `Scanner.Located`**
  ([`Silmaril/Formats/Tokenization/Vocabulary/Defs.lean`](../../Silmaril/Formats/Tokenization/Vocabulary/Defs.lean),
  [`Thms.lean`](../../Silmaril/Formats/Tokenization/Vocabulary/Thms.lean),
  [`Parse/Thms.lean`](../../Silmaril/Formats/Tokenization/Vocabulary/Parse/Thms.lean)):
  `Compiled.lookup?_eq_some_iff` equates qualified trie lookup with `v.family kind`;
  `lookupBytesLike?_eq` lifts exact lookup to any `[BytesLike α] [BytesLike.BytesToList α] [BytesLike.Functional α]`;
  row-preserving `Included` lifts lookup (`lookup?_embed`) and relational segmentation (`parse_embed`);
  and `Compiled.parse_slice` connects `Compiled.Parse` to `Scanner.locate` half-open byte intervals.
- **Tokenization ↔ `BytesLike` (explicit named adapter, never global):**
  `Tokenization.toBytesLike R` and `toBytesToList`
  ([`Silmaril/Formats/Tokenization/BytesLike.lean`](../../Silmaril/Formats/Tokenization/BytesLike.lean))
  turn a token family `R` on any `TokenListLike` carrier (such as `KTokens`) into `BytesLike` with
  alignment law `toBytesLike_encodeList_sound`.
- **Encoder graph ↔ Codec round-trip:**
  `EncRel.ofFun_decoderCompleteOn_iff`
  ([`Silmaril/Encoding/Codec.lean`](../../Silmaril/Encoding/Codec.lean)): decoder completeness on
  `ofFun enc` is equivalent to encoder correctness (`dec (enc a) = some a`) on `P`;
  `ofFun_functional_iff` equates relational functionality with `Function.Injective enc`.
- **Declarative grammar ↔ Relation / Format / Byte language:**
  - `Formats.Grammar.Ebnf.toRelation`
    ([`Silmaril/Formats/Grammar/Thms.lean`](../../Silmaril/Formats/Grammar/Thms.lean)) maps
    `Ebnf.System` functorially into `RelationCat` while transporting derivations (`Hom.derives`,
    `Hom.accepts`).
  - `Formats.Accept.Format.ofLanguage` / `lang_ofDecoder`
    ([`Silmaril/Formats/Accept/Format/Thms.lean`](../../Silmaril/Formats/Accept/Format/Thms.lean))
    relate `Silmaril.Formats.Format` to `ByteLang`.
  - `Formats.JsonWire.parse?_isSome_iff`
    ([`Silmaril/Formats/JsonWire/Thms.lean`](../../Silmaril/Formats/JsonWire/Thms.lean)) proves
    that an executable staged reader accepts **exactly** `JsonBytes.language .rfc8259`, via
    `Utf8.encode_mem_mul`, `JsonWire.Internal.lexes_of_tokensOf`, and `value?_eq_some_nil_iff`.
- **ASCII ↔ Unicode tokenizer triangle:**
  `Formats.Tokenization.Ascii` (`commutes`, `commutes_of_checked`, `consumeList_commutes`;
  see [`docs/formats/ascii-checked.md`](../formats/ascii-checked.md)) relates checked ASCII
  tokenization to `SimpleLispToken.tokenize` and UTF-8 bytes without claiming reader equivalence
  outside the `Simple` fragment.

### 4.2 Remainder handling (prefix vs. window-end vs. full-input)

Prefix parsers and full-input parsers do not have the same completeness law:

- **`ByteParse.Grammar` vs. `ByteParse.GrammarE`**
  ([`Silmaril/Parse/ByteParse/Defs.lean`](../../Silmaril/Parse/ByteParse/Defs.lean),
  [`Thms.lean`](../../Silmaril/Parse/ByteParse/Thms.lean)):
  `Grammar α` and `GrammarE α` bundle a spec `G` with a `parse : Parser α` without carrying a
  proof; completeness and soundness hold only under `Grammar.Lawful g` / `GrammarE.Lawful g`
  (`[g.Lawful]`, typically discharged by `grammar_lawful`):
  - Under `[g.Lawful]`, `g : Grammar α` satisfies `g.complete : Complete g.G g.parse` (and
    `g.sound : Sound g.G g.parse`): for any `h : g.G (enc a) a`, `Grammar.roundTrip` succeeds on
    `enc a ++ rest` for **any** trailing `rest`, stopping at `(enc a).length`.
  - Under `[g.Lawful]`, `g : GrammarE α` (for parsers delimited by the window end, such as `rest`
    and `untilEnd`) satisfies only `g.complete : CompleteAtEnd g.G g.parse` (so for `h : g.G l a`,
    `GrammarE.runAll_complete` succeeds on the whole input `l`). Wrapping a lawful `g : GrammarE α`
    in an explicit length frame (`GrammarE.sized n` / `GrammarE.sizedBy`) produces a prefix
    `Grammar α` whose `Grammar.Lawful` instance (`GrammarE.lawful_sized` / `lawful_sizedBy`)
    restores `Complete`.
- **`SExpReader.readPrefix` vs. `read`**
  ([`Silmaril/Formats/SExp/Reader/Thms.lean`](../../Silmaril/Formats/SExp/Reader/Thms.lean)):
  `readPrefix_iff` returns `(e, s')` after one datum (`readPrefix_print` additionally requires
  `PrintLaws N L text`, `N.wf e = true`, and `Follows text rest` so the following character does
  not merge into an atom); `read_iff` additionally requires `(L.next r).isEof = true` (only
  atmosphere remains).
- **Full-input EOI checks:** `JsonWire.Internal.value?_eq_some_nil_iff` requires `rest = []`;
  `JsonDemo.parseTokens` rejects any remaining tokens with `SyntaxErrorKind.trailingInput`;
  `ByteParse.eoi` fails with `Kind.trailing` when `i ≠ s`.

### 4.3 Progress and termination preconditions

Repetition combinators and lexer loops require explicit non-emptiness / strict progress — never
assume a loop terminates on nullable productions:

- `Tokenization.consumeList_progress`: `rest.length < input.length` requires `Sound R consume`,
  `Positive R` (no token admits `[]`), and `tokens ≠ []`.
- `ByteParse.Grammar.vec`, `sizedItems`, and `GrammarE.items` take an explicit proof of
  `NonEmpty g.G` (the parser does not inspect it at runtime; their `Lawful` completeness instances
  require both `[g.Lawful]` and `NonEmpty g.G`); `ByteParse.untilEndAux` checks `i < j` at runtime
  and fails with `Kind.stuck` on zero progress.
- `SExpReader.Lexer.next` guards every `L.step` with `L.size rest < L.size s`, returning `.error`
  if a token fails to shrink the state; this yields total fuel-bounded execution without fuel ever
  causing spurious failure (`readPrefix_iff`).
- `Grammar.Prefix.many` ([`Silmaril/Formats/Grammar/Prefix/Defs.lean`](../../Silmaril/Formats/Grammar/Prefix/Defs.lean),
  `many_models`): repeats greedily and requires `rest.length < input.length` on every successful
  step, failing (`none`) if the body succeeds without consuming input (witnessed by
  `many (literal []) [97] = none` in
  [`Silmaril/Formats/Grammar/Prefix/Checks.lean`](../../Silmaril/Formats/Grammar/Prefix/Checks.lean)).
- `Literal.Scanner.scanBy` always consumes at least one symbol per step, even on unknown misses
  (`scanBy_nonempty`).

### 4.4 Losslessness, trivia, and printer policies

Erasing whitespace, comments, or lexeme spellings changes which printer laws are satisfiable:

- **Proved impossibility of `BytePreserving` once trivia is erased**
  ([`Silmaril/Formats/SyntaxRel/Thms.lean`](../../Silmaril/Formats/SyntaxRel/Thms.lean),
  [`Silmaril/Formats/JsonDemo/SyntaxRel/Thms.lean`](../../Silmaril/Formats/JsonDemo/SyntaxRel/Thms.lean)):
  `SyntaxRel.renderDeterministic_of_bytePreserving` proves that any `BytePreserving` printer forces
  `RenderDeterministic`. Because `"null"` and `" null"` both recognize as `JsonDemo.Value.null`
  (`two_spellings_one_ast`, `render_not_deterministic`), **no** printer on `JsonDemo.Value` can be
  `BytePreserving` (`no_bytePreserving`), even though `canonicalNullPrinter` is faithful on `null`
  (`canonicalNullPrinter_faithful_null`).
- **Keep lossless byte partitioning separate from syntactic validity:**
  - `JsonWire.Concrete` certifies `partitions` and `serialize? = some source` independently of
    `IsCst` (`JsonWire.parseCst?_sound`).
  - `RelativeCST` ([`Silmaril/Formats/RelativeCST/Defs.lean`](../../Silmaril/Formats/RelativeCST/Defs.lean))
    keeps `CSLeaf.supplied` distinct from `CSLeaf.ref` so erased leaves cannot be mistaken for empty
    source content.
  - `Literal.Scanner.scanBy_lossless` / `scanBytes_lossless` guarantee flattening lexemes recovers
    the exact input; `skip_loses_spacing` proves `skipWhitespace` loses `"a b"` vs. `"a\tb"` even
    with retained offsets, and `emission_loses_mapped_spelling` proves `Token.emit` loses `"if"` vs.
    `"else"` when mapped to the same payload.

### 4.5 Ambiguity, prefix-coherence, and refusal to infer policy

Do not silently bake disambiguation, greediness, or single-answer assumptions into specifications:

- **`Option`-valued completeness requires prefix-freeness:**
  `Tokenization.prefixCoherent_of_complete` proves that an `Option`-returning consumer can be
  `Complete` **only** when `PrefixCoherent R` (for each token, no admitted spelling is a proper
  prefix of another, `prefixCoherent_iff`). Similarly, `ByteParse.Grammar.choice` requires disjoint
  1-byte lookahead predicates (`StartsWith`), and `ByteParse.Grammar.Lawful` implies unambiguity
  (`Grammar.functional`).
- **Concrete vs. abstract ambiguity are separate:** `SyntaxRel` distinguishes `CstAmbiguous`
  (two distinct CSTs for one byte string) from `AstAmbiguous` (two distinct ASTs);
  `astUnambiguous_of_cstUnambiguous` and `astAmbiguous_imp_cstAmbiguous` connect them when
  `AbstractFunctional Abs` holds (e.g., for `Lowering.graph`, `Lowering.graph_functional`), and
  `synthetic_ambiguous` witnesses the inhabited case. Note that `"null"` vs. `" null"` is
  *distinct bytes sharing one AST*, not parse ambiguity.
- **Lifted family intersections and unions do not commute with `lift`:**
  `Tokenization.lift_meet_counterexample` (two lifts admit the same bytes with different token
  boundaries) and `lift_join_counterexample` (mixing families across tokens) prove the strict
  inclusions `lift_meet_refines` and `join_refines_lift` cannot be reversed.
- **Longest-match scanners are not monotone under dictionary extension:**
  `Literal.Scanner.greedy_extension_changes_scan` proves that adding `">="` to a dictionary
  containing `">"` and `"="` changes the tokenization of `">="`. Conservative extension requires
  preserving misses at every actually probed key (`scanChars_extension` over `charQueries`).
- **Ordered `Option` choice vs. list-valued `Tokenization.Parser` vs. unordered `Ebnf.Derives`:**
  in `Grammar.Prefix.orElse` (`orElse_models`), a failed left branch retries the right branch at
  the original input, but once the left branch succeeds, a later `bind` failure does **not**
  backtrack to the right branch. [`Silmaril/Formats/Grammar/Prefix/Checks.lean`](../../Silmaril/Formats/Grammar/Prefix/Checks.lean)
  witnesses this exact boundary on `[97, 98, 99]`:
  `bind (orElse (literal [97]) (fun () => literal [97, 98])) (fun _ => literal [99])` returns `none`,
  whereas both `Tokenization.Parser` (`allHeaders` + `literal [99]`) and `Ebnf.Derives` succeed via
  the longer alternative.
- **Declarative grammars and relational vocabularies refuse segmentation/choice policy:**
  - `Formats.Grammar.Ebnf.Derives` treats `alternative` as nondeterministic union and `repetition`
    as finite concatenation, never ordered PEG choice or greedy munch.
  - `Tokenization.Vocabulary.Compiled.Parse`
    ([`Silmaril/Formats/Tokenization/Vocabulary/Parse/Defs.lean`](../../Silmaril/Formats/Tokenization/Vocabulary/Parse/Defs.lean))
    witnesses complete segmentations by nonempty `.ordinary` spellings only (while full-key lookup
    also admits empty keys and `.special` rows): it gives no priority among segmentations (no
    BPE/greedy/longest-match rule), defines no `.special`-token policy, and is relational rather
    than an executable tokenizer.
- **Acceptance verdicts refuse to conflate liveness and safety:** in `Silmaril.Semantics.Accept`
  ([`docs/accept.md`](../accept.md)), `neverRejects_not_subset_acceptsSome` separates safety
  ("never rejects") from existential acceptance ("some run accepts").

## 5. Worked patterns and verification

### Grounded patterns on `main`

- **Binary `ByteParse.Grammar` with automatic lawfulness:** build combinators from
  `ByteParse.Grammar.{byte,u32,le,name,vec,sizedBy,tagged,choice}` and discharge `g.Lawful` via
  `by grammar_lawful` ([`Silmaril/Parse/ByteParse/Thms.lean`](../../Silmaril/Parse/ByteParse/Thms.lean)).
- **Staged text reader proved exact against a byte grammar:** follow the 5-stage decomposition
  (UTF-8 transport → lexemes → lexer `step` → token grammar `TValue` → byte grammar induction)
  documented in [`docs/projects/formats/format-languages.md`](../projects/formats/format-languages.md#proving-a-reader-against-a-byte-grammar)
  and proved in [`Silmaril/Formats/JsonWire/Grammar/Thms.lean`](../../Silmaril/Formats/JsonWire/Grammar/Thms.lean).
- **Relational syntax & printer-policy witness:** see
  [`Silmaril/Formats/JsonDemo/SyntaxRel/Thms.lean`](../../Silmaril/Formats/JsonDemo/SyntaxRel/Thms.lean).
- **Ordered byte-prefix combinators & contrast with list/EBNF parsing:** see
  [`Silmaril/Formats/Grammar/Prefix/Checks.lean`](../../Silmaril/Formats/Grammar/Prefix/Checks.lean).
- **Typed byte-trie vocabularies & relational segmentation:** see
  [`Silmaril/Formats/Tokenization/Vocabulary/Examples.lean`](../../Silmaril/Formats/Tokenization/Vocabulary/Examples.lean).
- **Tokenization & literal scanner demos:** see
  [`Silmaril/Formats/Tokenization/Examples/SExpr.lean`](../../Silmaril/Formats/Tokenization/Examples/SExpr.lean),
  [`Silmaril/Formats/Tokenization/LispDemo/Examples.lean`](../../Silmaril/Formats/Tokenization/LispDemo/Examples.lean),
  and [`Silmaril/Formats/Tokenization/Literal/Demo/Thms.lean`](../../Silmaril/Formats/Tokenization/Literal/Demo/Thms.lean).

### Verification commands

Check the cited parser, grammar, and tokenization headers and witnesses with the pinned toolchain
(using `+Module` targeting for individual modules):

```sh
lake build --wfail \
  +Silmaril.Parse.ByteParse.Thms \
  +Silmaril.Formats.Grammar.Thms \
  +Silmaril.Formats.Grammar.Prefix.Thms \
  +Silmaril.Formats.Grammar.Prefix.Checks \
  +Silmaril.Formats.SyntaxRel.Thms \
  +Silmaril.Formats.Tokenization.Thms \
  +Silmaril.Formats.Tokenization.MonadicThms \
  +Silmaril.Formats.Tokenization.StatefulRelThms \
  +Silmaril.Formats.Tokenization.BytesLike \
  +Silmaril.Formats.Tokenization.Literal.Scanner.Thms \
  +Silmaril.Formats.Tokenization.Vocabulary.Thms \
  +Silmaril.Formats.Tokenization.Vocabulary.Parse.Thms \
  +Silmaril.Formats.Tokenization.Vocabulary.Examples \
  +Silmaril.Formats.JsonWire.Thms \
  +Silmaril.Formats.JsonDemo.SyntaxRel.Thms \
  +Silmaril.Formats.SExp.Reader.Thms \
  +Silmaril.Formats.Lemon.Semantics.Thms \
  +Silmaril.Encoding.Codec
```

## 6. Gaps and open proposals

- **Gap — no generic executable maximal-munch / BPE byte tokenizer in `Silmaril.Formats.Tokenization`:**
  as documented in [`Silmaril/Formats/Tokenization/LispDemo/Thms.lean`](../../Silmaril/Formats/Tokenization/LispDemo/Thms.lean)
  and [`Silmaril/Formats/Tokenization/Vocabulary/Parse/Defs.lean`](../../Silmaril/Formats/Tokenization/Vocabulary/Parse/Defs.lean),
  `Tokenization` provides byte denotation (`Family`/`lift`), token-sequence consumption
  (`consumeList`), exact full-key typed byte-trie lookup (`Vocabulary.Compiled.lookup?`), and
  policy-free relational segmentation (`Vocabulary.Compiled.Parse`), not a general executable
  segmentation algorithm recovering token boundaries under a priority policy (such as BPE or
  longest-match over raw arbitrary bytes). (`Literal.Scanner.scanBytes` covers UTF-8 dictionary
  scanning specifically; format readers like `JsonWire` and `SExpReader` supply dialect-specific
  lexers.)
- **Gap — no general bridge between `Formats.Grammar.Ebnf.System` and executable `ByteParse.Grammar`
  or `Grammar.Prefix.Parser`:** `Ebnf.Derives` is an unbiased nondeterministic CFG specification,
  `ByteParse.Grammar` targets binary `ByteArray` cursors with `Wasm.Binary` specs, and
  `Grammar.Prefix.Parser` fixes ordered `Option` choice with no backtracking across `bind` (Section
  4.5). No general compiler or equivalence theorem connects `Ebnf.System` to either executable layer;
  **Proposal:** any future bridge from `Ebnf.System` to `Grammar.Prefix.Parser` must state explicit
  disjointness/determinism hypotheses rather than asserting general equivalence.
