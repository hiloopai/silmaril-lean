# Checked Rust 2024 macro rules

Import `Silmaril.Languages.Rust.Grammar.MacroRules` for
`Grammar.parseMacroRulesDefinition : MacroRulesItem → Except Diagnostic MacroRulesDefinition`.
Pass it the item from the `Item.macroRulesItem` branch of `Frontend.parseItemFile`.
The same entry works for items inside inline modules. The file frontend still
accepts any balanced, lexer-admitted definition payload and returns its opaque
token trees. The optional second parse reads just that item's payload. It
carries the original item, including its header spans, payload and any item
terminator, into the result. Attributes and other decorations belong to the
surrounding item AST. [Entry point](../../../Silmaril/Languages/Rust/Grammar/MacroRules.lean)

## Admitted syntax

- One or more arms separated by `;` with one optional final `;`. The body
  may use any of the three delimiters admitted by the item parser. Each arm
  has one matcher group and one transcriber group, each with its written
  delimiter, joined by adjacent `=` and `>` punctuation. The result records
  both arrow spans and each arm semicolon separately from the item terminator.
- In a matcher, `$name:fragment` records a binding. In a transcriber,
  `$name` records an unresolved reference. Names include keywords, raw
  identifiers and `_`, except for the special `$crate` form. The dollar,
  name, colon and fragment have individual spans. Whitespace and ordinary
  comments may separate these tokens. A joint `::` is distinct from the binding
  colon.
- The fragment inventory is `block`, `expr`, `expr_2021`, `ident`, `item`,
  `lifetime`, `literal`, `meta`, `pat`, `pat_param`, `path`, `stmt`,
  `tt`, `ty` and `vis`. Raw spellings such as `r#ident` are accepted
  and retained as written, following the pinned compiler. These are tags
  on captured syntax. Edition-specific matching of fragments is an expansion
  concern.
- Both sides support nested groups and `$(...) sep? op` repetitions with
  `*`, `+` or `?`. A separator is a single grouped leaf such as `,`, `;`
  or a word, one lifetime token, or `=>`, `*=`, `+=`, `..`, `...` or `..=`.
  `MacroRepetitionSeparator.leaf` carries
  the original leaf and span. `.lifetime` carries the apostrophe and name
  spans and the written name, including any `r#` marker. This form requires
  a joint apostrophe, a following word and adjacent byte ranges. The optional
  operator `?` takes no separator. `.compound` carries the kind, each leaf
  span and the final leaf's spacing. Its `middleSpan` is present for a
  three-leaf compound. Dollar and other compound-punctuation
  separators are outside this slice. Joint `*=` and `+=` are distinct from repetition
  operators. A matcher repetition requires a nonempty body. A transcriber
  repetition may have an empty body at this stage.
- Ordinary leaves preserve spelling, punctuation spacing and UTF-8 byte
  spans. Ordinary groups and repetitions preserve both delimiter spans.
  Repetitions also carry the dollar, separator and operator spans as
  applicable. As in the opaque payload, grouping removes ordinary trivia
  and projects doc comments to attribute tokens with the comment's span.

The arm parser is bounded by the number of payload siblings. Within a rule
group the parser counts every leaf and group in its input forest. Each
recursive step decreases that budget and either consumes a sibling or descends
into children. Diagnostics refer to the offending token or group, or to a
zero-width position at the current closer when a required token is missing.
For a separator before `?`, the separator is the primary span and the operator
is the related span. A lifetime or compound's primary span covers all of its leaves.
Lifetime leaves in ordinary positions and character literal separators retain
their grouped representation. [Source-to-AST and diagnostic checks](../../../Silmaril/Languages/Rust/Frontend/MacroRulesChecks.lean)

The grammar records tokens and unresolved metavariable occurrences. Follow-set
and ambiguity checks, binding uniqueness, reference resolution, repetition
depth and count agreement, and checks for repetitions that can match empty
input are deferred. Matcher input parsing, fragment evaluation, transcription,
expansion, hygiene and scoping are outside this API. `$$`, `$crate`,
`${...}` metavariable expressions, and bare `$` are outside the admitted syntax.
The pinned Reference gives the rule syntax, repetition and follow-set rules.
[Rust Reference snapshot](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/macros-by-example.md)

## Declarative grammar and correspondence

`MacroRulesGrammar` derives a nonempty definition through
`MacroRulePrefix` for the first arm and `MacroRuleTail` for all remaining
siblings. The constructors require the two written groups, joint arrow,
inter-arm semicolons and optional trailing semicolon, and build the exact
result directly from those tokens. Each group uses its own closing
delimiter's start byte for its child-forest premise. The definition carries
the original opaque item and consumes the complete payload.
[Independent grammar](../../../Silmaril/Languages/Rust/Grammar/MacroRules/Defs.lean)

`parseMacroRulesDefinition_sound` and `parseMacroRulesDefinition_complete`
expose the envelope theorem with its delegated child-forest premise,
`ParsedMacroRuleContents`. The composed `parseMacroRulesDefinition_iff`
instantiates that envelope with the independent `MacroRuleForest` relation
described below. Arm-list soundness follows the decreasing parser fuel. For
completeness, each arm consumes four sibling trees, so the remainder fits the
original sibling-count budget after one step for a semicolon and the following
arm.
[Theorem interface](../../../Silmaril/Languages/Rust/Grammar/MacroRules/Thms.lean)

`MacroRuleForest` derives the complete child forest of either a matcher or
a transcriber. Its constructors retain ordinary leaves, build groups with
their written delimiters, and build repetitions using the independently
specified repetition tail. A matcher repetition has a nonempty input body.
Separate constructors in `MacroMetavariablePrefix` consume a word, colon,
and admitted fragment for a matcher binding, or just the word for a
transcriber reference. The fragment predicate uses the shared canonical
inventory and raw spelling projection. Every recursive descent uses the
child closer's start byte. Every remaining sibling is parsed using the
enclosing EOF, including the repetition tail after a child group.

`parseMacroRuleContents_iff` relates successful parses to exactly these
derivations for both sides. Soundness inducts on parser fuel. Completeness
shows that the tree count bounds the fuel needed for each derivation. Ordinary
leaves, groups, and metavariable prefixes consume their head tokens. A group
or repetition child has fewer trees than the incoming forest. The
repetition-tail and metavariable prefix lemmas give strict progress for their
sibling suffixes. The public theorem has no external fuel premise. Diagnostic
spans and precedence are checked by source fixtures, including malformed
matcher fragments and dangling transcriber dollars inside nested groups.
[Recursive proof](../../../Silmaril/Proofs/Languages/Rust/Grammar/MacroRules/Contents.lean)

`MacroRepetitionTailPrefix` independently specifies the portion after a
repetition's closing parenthesis. A leading operator consumes one leaf and
leaves all later siblings. `MacroRepetitionSeparatorPrefix` specifies one
non-dollar leaf, a lifetime projection, or a supported compound, followed by
a `*` or `+` in the tail grammar. A joint `*=` or `+=` cannot supply the operator.
`parseMacroRepetitionTail_iff` proves this correspondence for the production
helper with exact separator and operator spans, separator spacing, and
unchanged sibling suffix. Each separator form consumes a positive tree count,
which composes with operator progress in the recursive fuel proof. The source
fixtures exercise the opaque and checked frontends and print the axioms of the
correspondence theorems.
[Frontend fixtures](../../../Silmaril/Languages/Rust/Frontend/MacroRulesChecks.lean)

### Grouped compound punctuation

`parseCompoundPunctuationPrefix` recognizes `=>`, `*=`, `+=`, `..`,
`...` and `..=` at the start of a sibling list. It inspects at most three
leaves. Every nonfinal leaf must be joint. The independent
`CompoundPunctuationPrefix` relation allows `..` only when there is no
joint dot or equals continuation. The final leaf can have either spacing.
`parseCompoundPunctuationPrefix_iff` preserves the kind, each original span,
the final spacing and the untouched suffix. Its failure counterpart
excludes the declared prefixes, and `compoundPunctuationPrefix_width`
gives the exact number of consumed siblings. The existing arm boundary
requires `=>` from this recognizer. The repetition parser uses a recognized
compound as one separator and passes the remainder to the operator parser.
[Grouped-punctuation theorem interface](../../../Silmaril/Languages/Rust/Token/CompoundPunctuation/Thms.lean)

The source grouper projects punctuation to individual leaves. Its joint flag
typically records adjacent punctuation, as in the source-facing
`proc_macro::Punct` interface, and grouping separately projects a lifetime
as a joint apostrophe and a word. A joint flag alone does not establish a
compound spelling. In `=>+`, the `>` is joint and the `+` remains a
sibling. At the selected macro boundaries the pinned compiler glues `=`
with `>`, binary `*` or `+` with `=`, and `..` with a joint dot or
equals. Its `FatArrow`, `BinOpEq`, `DotDotDot` and `DotDotEq` kinds
have no further glue continuation. For example, `..=+=` contains two
adjacent compounds, and `....` starts with `...` and leaves one dot.
Whitespace or a comment splits the corresponding joint boundary.
Other spellings, such as `::` and `>>=`, use different compiler glue
rules. The recognizer specifies the declared family at a caller-supplied
token boundary. General retokenization and Rust parity are outside its scope.
[Pinned compiler glue](https://github.com/rust-lang/rust/blob/4d91de4e48198da2e33413efdcd9cd2cc0c46688/compiler/rustc_ast/src/token.rs#L971-L1030)
[Pinned proc_macro spacing](https://github.com/rust-lang/rust/blob/4d91de4e48198da2e33413efdcd9cd2cc0c46688/library/proc_macro/src/lib.rs)

## Pinned compiler observations

Rust 1.85.0 (`4d91de4e48198da2e33413efdcd9cd2cc0c46688`), Edition 2024, was
probed in three modes. `-Z parse-crate-root-only` checks the crate root and
collects balanced macro payloads. `-Z no-analysis` parses and expands without
running crate analysis, so it exercises macro definition checks and expands
any invocations in the input file. `--emit=metadata` runs the compiler through
metadata emission. Each macro definition and call below was supplied in the
same root file. [Pinned item parser](https://github.com/rust-lang/rust/blob/4d91de4e48198da2e33413efdcd9cd2cc0c46688/compiler/rustc_parse/src/parser/item.rs#L2182-L2260)
[Pinned macro token parser](https://github.com/rust-lang/rust/blob/4d91de4e48198da2e33413efdcd9cd2cc0c46688/compiler/rustc_expand/src/mbe/quoted.rs)

| Source case | Crate-root only | Without analysis and with metadata |
| --- | --- | --- |
| Nested repetitions, keyword names, raw names and raw fragment spelling | Pass | Pass |
| Empty definition, ungrouped arm, spaced arrow, missing or duplicate arm semicolon | Pass | Fail during definition processing |
| Missing or unknown fragment tag | Pass | Fail during definition processing |
| `($x:expr [a]) => {}` and `($x:ident $x:ident) => {}` | Pass | Fail on follow set and duplicate binding respectively |
| `() => {$x}` with no binding for `x` | Pass | Pass as an unused definition. An item-position `m!();` fails when parsing the expansion |
| `($($x:ident)*) => {$x}` | Pass | Pass unused. `m!(a);` fails for repetition depth |
| `($($x:ident),*; $($y:ident),*) => {$(struct $x { $y: () })*}` | Pass | Pass unused. `m!(A, B; field);` fails for unequal counts |
| Empty matcher repetition, missing quantifier or separator before `?` | Pass | Fail during definition processing |
| Empty transcriber repetition | Pass | Pass unused. `m!();` fails for lack of a repeating variable |
| `=>`, `*=` or `$` as a separator before `+` or `*` | Pass | Pass for the probed definitions |
| `$crate`, and bare `$` at the end of a group | Pass | Pass for the probed unused definitions |
| `$$` and `${count($x)}` in transcribers | Pass | Fail the stable feature gate |
| Mismatched physical delimiters | Fail | Fail before definition processing |

### Lifetime separator probes

Put each arm below in `macro_rules! m { … }` and use the three compiler
commands below. The results are for Rust 1.85.0, Edition 2024.

| Arm or invocation variant | Crate-root only | Without analysis and with metadata |
| --- | --- | --- |
| `($($x:ident)'a+) => {$($x)'a*}` | Pass | Pass |
| `([$($x:ident)'r#é /* gap */ +]) => {($($x)'λ*)}` | Pass | Pass |
| `($($x:ident)'static*) => {$($x)'_*}` | Pass | Pass |
| `($($x:ident)'a?) => {}`, or `($($x:ident)*) => {$($x)'a?}` | Pass | Fail because `?` takes no separator |
| `($($x:ident)'a) => {}`, or `($($x:ident)'a+=) => {}` | Pass | Fail because the repetition needs an operator |
| `($($x:ident)' a+) => {}` | Fail | Fail on the unterminated character literal |
| `($($x:ident)'a'+) => {$($x)'a'*}` | Pass | Pass with character literal separators |
| `($($x:expr)'a*) => {}` | Pass | Fail the fragment follow set during definition processing |
| `($($x:ident),*) => {$($x)'a*}` | Pass | Pass unused. Adding `m!(x,y);` fails when parsing the expansion |

The checked parser admits the lifetime token structurally even in the
`expr` follow-set example. The compiler's follow-set and expansion results
describe stages outside the checked grammar.

### Compound separator probes

Put each arm in `macro_rules! m { … }` and use the pinned commands below.
Crate-root-only parsing collects the displayed balanced payloads, including
those rejected during macro definition processing.

| Arm | Crate-root only | Without analysis and with metadata |
| --- | --- | --- |
| `([$($gen:ident)=>+]) => {($($gen)*=*)}` | Pass | Pass |
| `($($x:ident)+=*) => {$($x)=>+}` | Pass | Pass |
| `($($x:ident)*= /* gap */ +) => {}` | Pass | Pass |
| `($($x:ident)=>?) => {}` or `($($x:ident)*) => {$($x)+=?}` | Pass | Fail because `?` takes no separator |
| `($($x:ident)= >+) => {}` or `($($x:ident)=/*gap*/>+) => {}` | Pass | Fail on the split separator |
| `() = > {}` | Pass | Fail on the split arm arrow |
| `($($x:ident)* =+) => {$($x)+ =*}` | Pass | Pass with bare repetition operators and following punctuation |
| `($($x:ident)=>>+) => {}` or `($($x:ident)=>+=) => {}` | Pass | Fail because the following token is not an operator |
| `($($x:ident)::+) => {}` | Pass | Pass. This compound is outside the checked separator slice |
| `($($x:expr)*=*) => {}` | Pass | Fail the fragment follow set. The checked grammar captures the separator structurally |

### Dotted separator probes

Run the [pinned probe script](rust-macro-rules-dot-probe.sh) with Rust
1.85.0 installed through rustup. It checks the compiler hash and the
statuses for crate-root-only parsing, parsing and expansion without
analysis, and metadata emission.

| Cases | Crate-root only | Without analysis and with metadata |
| --- | --- | --- |
| `..`, `...` and `..=` as separators for `*` or `+` in matchers and transcribers | Pass | Pass for the probed definitions |
| Space between the first two dots, a comment between the second and third dots, or space before `=` in `..=` | Pass | Fail when the next token cannot serve as the operator |
| `....+`, `...=+` and `..=+=` after a repetition group | Pass | Fail on the token after the first separator |
| `..=?` | Pass | Fail because `?` takes no separator |
| `...` after an `expr` capture | Pass | Fail the matcher follow set |
| `<<=` and `>>=` as separators | Pass | Pass. Shift punctuation is outside this recognizer |

The successful separator probes exercise unused definitions. Expression
range syntax, matcher validation and macro expansion are outside this grammar.

Reproduce the stage distinction by replacing the source in this script with
the desired case. The shell prints the three exit statuses.

```bash
rustup toolchain install 1.85.0 --profile minimal
rustc +1.85.0 --version --verbose
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
cat > "$temp/probe.rs" <<'RS'
macro_rules! m { ([$($gen:ident)=>+]) => {($($gen)*=*)} }
RS
compiler=(rustc +1.85.0 --edition=2024 --crate-name macro_probe --crate-type=lib -A unused_macros)
RUSTC_BOOTSTRAP=1 "${compiler[@]}" -Z parse-crate-root-only "$temp/probe.rs"
echo "$?"
RUSTC_BOOTSTRAP=1 "${compiler[@]}" -Z no-analysis "$temp/probe.rs"
echo "$?"
"${compiler[@]}" --emit=metadata "$temp/probe.rs" -o "$temp/probe.rmeta"
echo "$?"
```

Run the Lean source fixtures with the repository's pinned toolchain.

```sh
lake build --wfail +Silmaril.Languages.Rust.Token.CompoundPunctuation.Checks \
  +Silmaril.Languages.Rust.Frontend.MacroRulesChecks
```
