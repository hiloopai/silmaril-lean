# Lem source syntax and file parser

[Surface.Defs](../../../Silmaril/Logic/Lem/Surface/Defs.lean) reads a whole Lem file.
[Surface.Syntax.Defs](../../../Silmaril/Logic/Lem/Surface/Syntax/Defs.lean) exposes the
untyped datatypes separately. The parser has no I/O or Lean syntax extensions.

```lean
module
import Silmaril.Logic.Lem.Surface.Thms
meta import Silmaril.Logic.Lem.Surface.Defs

open Silmaril.Logic.Lem.Surface

#eval (parseFileNamed "demo.lem" "open import A.B let f x = x").map
  (fun f => f.imports.map (·.root.val))
```

`parseFileNamed filename source` returns `Except Diagnostic File`.
`parseFile source` uses `<input>` as the filename. Success retains the original
text and all declarations in order. Failure reports a range and message.
Physical offsets are zero-based UTF-8 bytes, with the end excluded. Diagnostic
lines and byte columns start at one and honor line directives. Spans on names,
types, lengths, patterns, expressions and declarations allow source lookup.
Comments and optional separators remain in the source text. Grouping parentheses
have nodes. Infix names in prefix position lose their surrounding punctuation
in the name value.

The optional [file theorem header](../../../Silmaril/Logic/Lem/Surface/Parser/Source/Thms.lean)
characterizes success and rejection for the [whole grammar](#mixed-files-and-whole-source-equivalence).
It covers every declaration constructor at every module depth. The
[numbered certificate](#c1-status-of-numbered-file-derivations) connects
that parser to the source productions and checks all fields of its tree.

## Reference

The [Cambridge manual](https://www.cl.cam.ac.uk/~pes20/lem/built-doc/lem-manual.html)
describes file organization in §6, the grammar in §7 and backend linking and classes
in §§8–9. For acceptance, precedence and ambiguities use the actual lexer, grammar
and semantic actions in [rems-project/lem at `3802cb04b53d5f1096a464e51ecbfb2a750a7ccd`][lem].
The repository also contains a [versioned manual][manual].

| Artifact | SHA-256 |
| --- | --- |
| Cambridge HTML consulted | `c85516746f0649a4a444e3d2ffa318f270fcba72aec251ce88d313c0e34fbbd4` |
| Versioned HTML | `8932a4e60d2b1bb09fbd2d8f0f40494972cad80ceb968b776e1e814ea565e567` |
| [`src/lexer.mll`][lex] | `7831578006728b1b69098929ad0aa84c0ef47b43424e62cf233e94854f130b36` |
| [`src/parser.mly`][grammar] | `e1865296519cacf6910af933b391868a15cb49e6a219bd96a188a3f06d8b916e` |
| [`src/util.ml`][unescaped] | `7b7199effa0ed58eb8e2f1262b678d8d170c0aff1bd69c935bd4527bbaf49459` |
| [`src/ast.ml`][ast] | `a8c94ecda0181551705ff05b9ff98479278e180c8c65376b6fabeebe377c2184` |
| [`tests/backends/let_rec.lem`][fixture] | `203d09e29cb37cbbf5077acd1261059571c5a83af6e6419c47d4bc8785ce9c1a` |

The [recursive-function fixture](../../../Silmaril/Logic/Lem/Surface/Fixtures/let_rec.lem)
is byte-for-byte upstream source under the [Lem BSD notice](../../../NOTICES/Lem/LICENSE).
The replay fetches the remaining inputs and builds the upstream parser in a temporary directory.

## Language coverage

Rule numbers are from `ocamlyacc -v` on the pinned grammar. The replay checks
a successful reduction of every included rule in the reference and compares the
resulting normalized trees with Lean. This measures production coverage. It
does not establish agreement for every combination of productions.

| Manual § | Source rules | Implemented forms |
| --- | --- | --- |
| 7.1–2 | 1–23, 48–58 | Dotted paths, prefix operators, escaped names, type and length variables, booleans, unit, bits, four integer bases, strings and characters |
| 7.3, 7.8 | 24–47, 232–253 | Type application, backend types, lengths, products, arrows, class constraints and fixed or bounded lengths |
| 7.4 | 61–94 | Wildcard, application, alias, annotation, offset, record, vector and vector concatenation, tuple, list, cons and literals |
| 7.5, 7.14 | 95–211 | Application, fields, slices, infix tiers, functions, local bindings, cases, updates, quantifiers, collections, comprehensions and monadic binds |
| 7.6 | 212–231 | Named relations, witnesses, checks, derived functions, typed binders, premises and conclusions |
| 7.9, 7.13, 8 | 260–306, 357–361 | Seven targets, exclusions and `non_exec`, renaming, ASCII representations, fixity, special and undefined replacements, sorts, flags, messages, termination and pattern matching |
| 7.11, 7.14–16, 9 | 254–259, 307–316, 329–334 | Specifications, classes and instances, assertions, lemmas, theorems, plain, inline, transformation and recursive bindings |
| 7.7, 7.10, 7.17 | 317–328, 335–356, 367–376 | Type groups, name restrictions, modules, aliases, import/open/include combinations, backend imports, optional `;;` and EOF |

Rules 59–60 require `Bin` and `Hex` tokens whose lexer rules are commented out.
Active binary and hexadecimal literals produce numeric tokens. Rules 362–366
for semicolon-separated backend names have no callers. Rules 0 and 377 are
generated entry machinery. The unused declaration record in manual §7.12 has
no production here.

**No active lexical form or reachable numbered production is currently
known to be missing from Surface.** The [lexical audit](#longest-match-and-terminal-priority)
and the reduction counts below support this inventory. Unproved agreement
on combinations of rules, ambiguous input and the external lexical and
semantic actions remains a separate [C1 question](#c1-status-of-numbered-file-derivations).
See [language and proof coverage](lem-coverage.md) for limitations in
elaboration and execution after parsing.

### Following a parsed declaration

Use the [whole-file checkpoint](lem.md#whole-file-checkpoint) for original
import closures and the [declaration inventory](lem-coverage.md#declaration-inventory)
for per-form obligations. Four checks matter when applying the manual.

- **Files (§§6.1, 7.10, 7.17).** [`SourceDevelopmentWith.numbered`](../../../Silmaril/Logic/Lem/Elaboration/Grammar/Thms.lean)
  covers the input order. [`sources_eraseBuild`](../../../Silmaril/Logic/Lem/Reconstruction/Expression/Files.lean)
  recovers complete files in dependency order from the saved scopes, even
  skipped definitions inside modules. A single prover selection can skip
  `let {ocaml} x : bool = []` even though the pinned checker rejects its
  body. Use [paired checking](lem-cross-target.md#bodies-excluded-by-both-selections)
  for additional typing evidence. A bare erased Core term carries no such file history.
- **Implicit types (§§7.3–5, 7.8, 9).** [Ordinary inference](lem-elaboration.md#joint-inference-with-written-types)
  shares rigid annotations across a definition, instantiates global schemes
  freshly and keeps local lets monomorphic. An ascription checks a type.
  It cannot coerce `bool` to `list bool`. Overloaded numerals, dictionary
  selection and length entailments have [separate rules](lem-coverage.md#obligations-by-construct).
  Independent holes in formal and expression types work together.
  The [example](../../../Silmaril/Logic/Lem/Elaboration/Examples/Formals.lean)
  proves the equation for `let f x = ((x,x) : _ * _)`.
  [Structured annotations](lem-elaboration.md#tuple-boundaries-and-symbolic-lengths-in-partial-annotations)
  preserve the arity of `_ * _ * _` and the bound length in `vector _ ''n`.
  Ordinary inference still declines `let f x y = (fun z -> (x : 'a)) y`.
- **Backend operations (§§7.9, 7.13–14, 8).** Renames and printer fixities leave
  the source tree intact. [Typed expansion](lem-directives.md#typed-expansion)
  requires agreement to replace a live body. The pin accepts `val f : bool -> bool`,
  `let f x = x`, `let lem_transform f x = false` in sequence. There is no
  such agreement at `true`. Foreign code, opaque carriers and termination
  requests need their own interpretations or proofs.
- **Claims (§§6.4, 7.11).** [Shallow obligations](lem-shallow.md#polymorphic-claims)
  retain selected assertions, lemmas and theorems. A closed Boolean can
  compute to false. An open matrix needs proof at every allowed input.
  The [pinned assertion check](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L2589-L2642)
  rejects `assert p : (fun (g : 'a -> 'a) -> true) (fun x -> x)` but accepts
  the corresponding lemma. Silmaril keeps both as schemas outside the
  concrete claim list. Linking either proves no claim and runs no external prover.

### Decisions that affect the tree

- Long identifiers remain unresolved. `x.y` is one path, whereas `(x).y` is
  a field selection. `let f x = e` binds a function and `let (f x) = e`
  binds a pattern. `type t = C` is an abbreviation and `type t = | C`
  declares a constructor.
- From weakest to strongest, the infix levels are `-->`, `||`, `&&`,
  comparison, `@` and `^`, `::`, additive, multiplicative and exponentiation.
  Comparison, additive and multiplicative levels associate left. The others
  associate right. `>=` and its extensions lack the right-extending alternatives
  available to other comparison operators. Declared backend fixities do not
  change source precedence.
- The lexer handles nested comments, longest matches, the special spaces in
  `( * )`, and numeric line directives. Even mid-line, a complete directive
  ending in LF wins over `#0` or `#1`. Strings preserve spliced escape spelling
  and decoded UTF-8. Directives and type name sections use the spliced spelling.
  Character escapes retain their spelling and numeric code, including three-digit
  values outside the byte range. The parser permits them. Using those values
  as characters requires a separate range check.
- Files and module bodies must be nonempty. The parser rejects trailing
  unrecognized input. Backtick forms represent explicit Lem backend syntax.

## Verification

```sh
make check CHECK_TARGETS="+Silmaril.Logic.Lem.Surface.Thms +Silmaril.Logic.Lem.Surface.Tests \
  +Silmaril.Logic.Lem.Surface.Parser.Certificate.Mly.Tests +Silmaril.Logic.Lem.Surface.Parser.Certificate.Tests \
  +Silmaril.Logic.Lem.Surface.Parser.Certificate.Lexicon.Tests \
  +Silmaril.Logic.Lem.Surface.Parser.Literals.Thms \
  +Silmaril.Proofs.Logic.Lem.Surface.Parser.Examples"
python3 tests/lem/check.py
```

The [offline guards](../../../Silmaril/Logic/Lem/Surface/Tests.lean) inspect
scope, grouping, ranges and the recursive fixture. The [differential replay](../../../tests/lem/check.py)
needs Git, Python 3.10+, the project Lean toolchain, 64-bit OCaml, ocamlbuild,
ocamlfind, Zarith and Yojson. Pass a local Lem Git repository as the optional
argument to fetch the same commit offline. It runs `Parser.file (Lexer.token [])`
before typechecking and records reductions with `OCAMLRUNPARAM=p`.

| Input | Matching ASTs | Matching rejections |
| --- | ---: | ---: |
| All tracked `.lem` files | 73 | 2 |
| [Upstream type-error suite][errors] with its prelude | 170 | 1 |
| Local cases | 61 | 88 |
| All ordered infix terminal pairs with two choices of final operand | 528 | 50 |
| Nested declarations, class fields, selectors and conflict cases | 26 | 20 |

The 73 files have 7,213 top-level declarations and cover 321 source rules.
The local positives bring coverage to **369 of 369**. The two rejected files
are `tests/backends/renames.lem` and `tests/val_spec.lem`. The type-error
suite contributes 476 declarations. Its 143rd snippet uses the postfix
type syntax `'a list` and fails to parse.

The [OCaml adapter](../../../tests/lem/reference.ml) and [Lean projection](../../../tests/lem/Compare.lean)
compare ordered constructor trees, paths, literals, annotations, binding heads,
rules and directives. A separate `--sites` projection checks the physical
start and end of **every** declaration, including inside modules, and
whether it is followed by `;;`. It also checks module, class, method and
specification name ranges and the type ranges of methods and specifications.
Lean obtains the separator from the next token across intervening trivia.
OCaml stores it on the declaration. Both projections agree on 858 files
and 161 rejections. They omit other ranges, trivia, optional punctuation
inside declarations and the spelling of prefix names. Rejections check
failure only. The Lean
lexer runs before parsing, so error selection and wording can differ from
upstream. The input is a Lean UTF-8 string. Fixity and line directive numbers
use the nonnegative range of a 64-bit OCaml int. The implementation uses
structural recursion with input-derived bounds.

A separate token replay checks 160 streams and 160 rejections. It
includes all 256 hexadecimal and 1,000 decimal character escapes, all single-byte string
escapes, Unicode boundary cases, nested comments, gaps, directives,
escaped identifiers and quoted backend names. It checks payloads,
byte offsets, logical positions and EOF. For string tokens, OCaml's
subsidiary rule leaves the lexbuf start on the **closing quote**.
Also, OCaml calls `Lexing.new_line` **after** splice indentation.
Lean includes both quotes and counts the indentation in the new line's
byte column. The replay checks Lean's opening quote and accounts for
these two differences explicitly. It compares lexical rejection without
equating OCaml exception text or positions to Lean diagnostics.

### Longest match and terminal priority

The [token forms](../../../Silmaril/Logic/Lem/Surface/Lexer/Priority/Defs.lean)
describe complete spellings and payloads **without a right-hand boundary test**.
For example, both `0` and `0x2` are forms at the start of `0x2g`. Only the
latter is longest. [`lexical_iff_longest`](../../../Silmaril/Logic/Lem/Surface/Lexer/Priority/Thms.lean)
proves for **any** logical position, spelling, suffix and kind that

```lean
Lexical p xs rest k ↔ TokenForm xs k ∧ Longest xs rest
```

`Longest` compares all token forms, the comment opener and complete
line directives starting at this character. Each competing prefix of
`xs ++ rest` must be a prefix of `xs`. `longest_iff_bytes` gives the
equivalent comparison of UTF-8 byte widths. It does not require the suffix
to tokenize. The proof recovers each local boundary test by constructing
a longer match if that test fails. In the other direction, prefix lengths
are bounded by the input. Any greatest match must agree with the unique
local lexical result.

| Competing forms | Selection |
| --- | --- |
| Identifier, reserved word, type or length variable | `word_eq_identifierKind` identifies the exact reserved spellings on valid identifier text. `letx` is a name. `let` is a symbol. Two backslashes followed by `let` give a name. One or two primes followed by identifier text give variables. |
| Numeral, bit, directive | `radix_exact` restricts markers to `b B o O x X`. At a hash, `directive_iff_start` requires zero or more spaces or tabs, a decimal digit, any characters except CR and LF, then LF. `#1` at EOF is a bit. `#1 anything` followed by LF is a directive. The maximal decimal run supplies the line. Overflow fails after selection. |
| Punctuation, operator, comment | Dot and colon can continue an operator but cannot start a variable-length run. `SkipStart.wins` proves every token competing with a comment opener or directive is strictly shorter. An unterminated comment cannot fall back to `(`. |
| Character, string, backend name | The quoted forms use `CharCode`, `StringBody` and `backendChar`. The escapes are backslash, the two quotes, `n t b r`, three decimal digits or lowercase `x` and two hex digits, each introduced by a backslash. A string splice requires backslash, LF and nonempty horizontal indentation. Backticks allow an empty name and raw CR but exclude tab, LF, double quote and embedded backtick. |

[`Lexicon.operator_tag`](../../../Silmaril/Logic/Lem/Surface/Parser/Certificate/Lexicon/Thms.lean)
proves that on every operator run with a legal initial character, the
[numbered terminal][cert-tags] agrees with the **first rule matching the
whole run** in the [ordered tables](../../../Silmaril/Logic/Lem/Surface/Parser/Certificate/Lexicon/Defs.lean).
For example, `**+` matches two families and gives `StarstarX`.
`>=` gives `GtEq`, while `>=+` gives `GtEqX`. A run starting with
`!`, `?` or `~` gives `X`. `tokenize_tag` guarantees a terminal for
every emitted token, including EOF, even if parsing fails.

`tokenize_ok_iff` characterizes the entire successful stream by
`Partition`, which combines these maximal forms with the existing
comment, whitespace and directive rules. `Partition.unique` gives
determinism. `Partition.lexeme` recovers the physical spelling and
suffix of any non-EOF token. `TokenForm.tokenize` proves that reading
that spelling alone gives the same kind and payload followed by EOF,
with fresh locations and gap. This is a single-token round trip.
Concatenating spellings without their original trivia can merge tokens.

The [examples](../../../Silmaril/Logic/Lem/Surface/Parser/Certificate/Lexicon/Tests.lean)
apply the partition to the same token array as a numbered file derivation
and exclude shorter or misclassified tokens. The [source check](../../../tests/lem/lexicon.py)
extracts 75 reserved words including Booleans, 17 punctuation forms,
2 bits, 15 fixed operators, 8 ordered operator families and the plain
character and operator alphabets from the hash-checked [lexer][lex].
Lean checks the proposed tables, character classes and terminal choices.
The extraction is a Python procedure specific to the pin. The Lean
theorems concern the stated forms on Unicode scalar input. They do not
verify that procedure, ocamllex, the OCaml actions or the external UTF-8
validator.

### Character grammar

The [character grammar](../../../Silmaril/Logic/Lem/Surface/Lexer/Grammar/Defs.lean)
specifies the physical text, lookahead, payload and locations independently
of the scanning loop. It shares the keyword and infix-word classifier
`word`, the character and string relations, Lean's UTF-8 predicate and
the existing token types.

- `Run.longest` proves maximality against any other prefix in the same
  character class. `NumberSyntax` assigns a positional value to the
  maximal decimal, binary, octal or hexadecimal digits. A base marker
  counts only with a valid first digit. Thus `0x` splits into `0` and
  `x`. `Atom` distinguishes two-character punctuation from operator
  runs, prime-prefixed variables, bits, characters and identifiers.
  Escaped identifiers interpret **each UTF-8 byte as Latin-1**.
  Backtick names retain the original Unicode text.
- `Balance` parses nested comment delimiters up to the first return
  to zero. `Directive` requires a decimal line number and a terminating
  LF with no intervening CR. A complete quoted name changes the
  logical file. A directive resets the gap to adjacent, even after a
  comment. One space following adjacency gives the single-space gap.
  A second space, tab, LF or comment gives the other gap.
- `after` counts LF characters and bytes since the last LF. It composes
  across concatenation. A directive overrides the logical line and
  column but still advances the byte offset through the LF.
- `Fault` and `BrokenBody` specify the first failed lexical form and
  the diagnostic's exact message and range. Cases include unclosed
  comments, backend names and strings, oversized directives, invalid
  escapes, escapes above 255, invalid decoded UTF-8 and invalid tokens.

In the [theorem header](../../../Silmaril/Logic/Lem/Surface/Lexer/Grammar/Thms.lean),
`ScanSyntax.total` and `ScanSyntax.unique` give exactly one result for
every character list, starting position and gap. `tokenize_iff`
identifies that result with the public lexer, including on empty or
malformed input. The proof works for any scanner budget at least the
remaining scalar count. A string body of length `n` needs at most
`n + 1` steps through its closing quote. These are recursive budgets.
They impose no external size limit and give no bound on total runtime.

The [file theorem header](../../../Silmaril/Logic/Lem/Surface/Parser/Source/Thms.lean)
combines this result with the declaration grammar. For example, an
unmatched opening comment determines the exact file diagnostic, even
with arbitrarily many nested delimiters.

```lean
module
import Silmaril.Logic.Lem.Surface.Parser.Source.Thms

open Silmaril.Logic.Lem.Surface Lexer

example {fn src file decl} (h : parseFileNamed fn src = .ok file) (hm : decl ∈ file.decls) :
    ∃ xs : List Char, xs ≠ [] ∧
      src.toByteArray.extract decl.span.start.offset decl.span.stop.offset = (String.ofList xs).toByteArray := by
  obtain ⟨xs, hs, hn⟩ := parseFileNamed_decl_slice h hm
  exact ⟨xs, hn, hs.extract⟩

example (fn : String) {xs n} (h : Balance [] 1 xs (n+1)) :
    let p : Position := {file := fn}
    let cs := '(' :: '*' :: xs
    parseFileNamed fn (String.ofList cs) =
      .error ⟨⟨p, after p cs⟩, "unterminated comment"⟩ := by
  apply parseFileNamed_lex_error
  rw [String.toList_ofList]
  exact .fault (.comment h)
```

### Physical token ranges

The [lexer theorems](../../../Silmaril/Logic/Lem/Surface/Lexer/Thms.lean)
apply to arbitrary filenames and Lean strings, including empty input.
`tokenize_stream` proves that every successful run partitions the characters
into trivia and nonempty lexemes. The ranges are ordered and disjoint.
There is exactly one EOF, at the physical end of the source. The number
of other tokens is at most the number of Unicode scalar values.
`tokenize_error` bounds both offsets and rules out the scanner's zero-width
budget failure. The proof tracks the remaining character count through
comments, directives, strings and escapes.

For example, every symbol token selects its own bytes in the original file,
even after a line directive.

```lean
module
import Silmaril.Logic.Lem.Surface.Lexer.Thms

open Silmaril.Logic.Lem.Surface.Lexer

example {filename source ts t op} (h : tokenize filename source = .ok ts)
    (ht : t ∈ ts.toList) (hk : t.kind = .sym op) :
    source.toByteArray.extract t.span.start.offset t.span.stop.offset = op.toByteArray := by
  obtain ⟨xs, hx, _, hs⟩ := (tokenize_stream h).slice ht (by simp [hk])
  rw [hk] at hs
  cases hs
  exact hx.extract
```

The stronger judgment projects to this partition via `ScanSyntax.stream`.
`ScanSyntax.lexeme` recovers a token's actual prefix, spelling, suffix
and exact lexical production. `ScanSyntax.error_slice` locates a
nonempty diagnostic slice on a lexical failure. `Slice.unique` and
`Slice.extract` identify the exact bytes. For character access,
`Slice.scalars` supplies indices into `source.toList` and proves that
encoding the corresponding prefixes gives the byte offsets.
`byteSize_bounds` gives one to four bytes per scalar. Using the offsets
directly as character indices can select the wrong text or exceed the
list length. Raw input is a Lean string, so arbitrary ill-formed UTF-8
source buffers are outside the theorem.

### String and character bytes

The pinned [string rules][str-rules] splice a backslash followed by LF and
one or more spaces or tabs. They retain escape spelling and validate the
bytes produced by [Util.unescaped][unescaped]. For a string token
`.str spelling decoded`, use `Literal.stringBytes decoded` to obtain the
`List UInt8` payload. This accessor only needs `Surface.Syntax.Defs`.

| Lem text | Byte values in hex | Source lexer |
| --- | --- | --- |
| `"ÿ"` or `"\xC3\191"` | `c3 bf` | Accepts both, with different spellings |
| `"\xFF"` or `"\255"` | `ff` | Rejects invalid UTF-8 |
| `#'\xFF'` | `ff` | Accepts character code 255 |

The [lexer](../../../Silmaril/Logic/Lem/Surface/Lexer/Defs.lean) also exposes
`readStringBytes?` for **unquoted** bodies before validation. It returns
`Option ByteArray`. Plain Unicode characters contribute their UTF-8 bytes.
Each escape contributes exactly one byte. Use `\"`, `\'`, `\\`, `\n`, `\r`,
`\t`, `\b`, `\x` with two hex digits, or `\` with three decimal digits.
A line splice consumes the full indentation and contributes no bytes.
An unescaped quote, malformed escape or numeric value above 255 fails.

- `readStringBytes?_iff` characterizes the reader by the independent
  `StringBody physical spelling bytes` grammar. `readStringBytes?_escape`
  gives a round trip through `escapeStringBytes` for every byte list.
- `Stream.string_bytes` applies to any string token in a successful file
  tokenization. It recovers the quoted physical slice and proves that
  rereading either the physical body or the stored spelling returns
  exactly `decoded.toUTF8`. This guarantee requires a token from the
  stream. Arbitrary hand-built `Literal.str` fields can disagree.
  `Stream.char_code` recovers a character's spelling and numeric value.
- For a body satisfying the grammar, `StringBody.tokenize` gives the
  exact string token and EOF on successful `String.fromUTF8?` and lexer
  failure otherwise. The [parser theorem][literal-thms] `string_literal`
  produces the expression and pattern ASTs for that standalone source.
  It also proves that `stringVal` reads the spliced spelling. These results
  use Lean's UTF-8 predicate. Equivalence with the OCaml validator remains open.

For any Lean string, the hexadecimal printer supplies the grammar
derivation needed to recover the original payload from source.

```lean
module
import Silmaril.Logic.Lem.Surface.Parser.Literals.Thms

open Silmaril.Logic.Lem.Surface Lexer Parser

example (text : String) :
    let body := escapeStringBytes (Literal.stringBytes text)
    ∃ ts span, tokenize "demo" ("\"" ++ body ++ "\"") = .ok ts ∧
      Reads expr ts 0 ⟨span, .lit (.str body text)⟩ 1 := by
  obtain ⟨ts, span, ht, _, _, _, he, _⟩ :=
    string_literal (escapeStringBytes_spec (Literal.stringBytes text)) "demo"
  refine ⟨ts, span, ?_, by simpa using he⟩
  simpa [String.ofList_append, String.ofList_cons, String.append_assoc] using ht
```

### Numeric expressions

[Parser.length](../../../Silmaril/Logic/Lem/Surface/Parser/Types.lean)
reads lengths in type arguments, range constraints and vector indices.
[LengthSyntax](../../../Silmaril/Logic/Lem/Surface/Parser/Grammar/Defs.lean)
states the seven [numeric productions][nexp] independently of the parser.
A length variable (`''n`), a decimal natural or a parenthesized sum is an
atom. Products bind more tightly than sums. Both associate to the right.
Every pair of grouping parentheses contributes its own node.

The [parser theorems](../../../Silmaril/Logic/Lem/Surface/Parser/Thms.lean)
use half-open token intervals. Given successful tokenization,
`length_source_iff` characterizes success from any starting index by the
grammar, preservation of the token array and a stopping condition. The
following token must be neither `*` nor `+`. Every terminal has its
original source slice. `LengthSyntax.endpoints` and `LengthSyntax.bounds`
give the exact first and last token positions and physical bounds for
any subtree.

`length_whole_iff` requires the cursor to stop at EOF. For example,
`2 )` has a valid length prefix but is not a whole length. `2 +` has
no successful length parse, since the parser cannot stop before the
operator. A base-prefixed numeric token cannot stand for a decimal
length. The following proof constructs the exact tree for
`a + b * c + rest`, with arbitrary atoms and an arbitrary final sum.

```lean
module
import Silmaril.Logic.Lem.Surface.Parser.Thms

open Silmaril.Logic.Lem.Surface Silmaril.Logic.Lem.Surface.Parser

example {filename source ts a b c rest i j k p m q}
    (lex : Lexer.tokenize filename source = .ok ts)
    (ha : LengthSyntax (SourceAt source ts) .atom 0 a i)
    (hp : SourceAt source ts i (.sym "+") p)
    (hb : LengthSyntax (SourceAt source ts) .atom (i+1) b j)
    (hm : SourceAt source ts j (.sym "*") m)
    (hc : LengthSyntax (SourceAt source ts) .atom (j+1) c k)
    (hq : SourceAt source ts k (.sym "+") q)
    (hr : LengthSyntax (SourceAt source ts) .sum (k+1) rest (ts.size-1)) :
    Reads length ts 0 (join LengthNode.plus a
      (join LengthNode.plus (join LengthNode.times b c) rest)) (ts.size-1) :=
  (length_whole_iff lex).mpr
    (.plus (.product ha) hp (.plus (.times hb hm (.product hc)) hq hr))
```

On arbitrary supplied token arrays, `length_sound` holds even without EOF.
`length_complete` requires a following token and the same stopping
condition. Its proof uses the interval length to bound recursion and
the final lookahead in each loop. `chainRight_sound` and
`chainRight_complete` lift operand specifications to other right-associative
productions. These results do not check name resolution, numeric constraints,
or the generated OCaml parser.

### Names, paths and types

The [type grammar](../../../Silmaril/Logic/Lem/Surface/Parser/Types/Defs.lean)
follows the [name and type productions][types]. `NameSyntax` retains the
prefix operator gap rule. `PathSyntax` requires a name on each side of
every dot. `TypeSyntax` includes wildcards, variables, paths, backend
names, type and length arguments, grouping, flat tuples of two or more
items, and right-associative arrows.

The [soundness theorems](../../../Silmaril/Logic/Lem/Surface/Parser/Types/Thms.lean)
apply to every successful `Parser.name`, `Parser.path` or `Parser.ty`
run, at any index. Each preserves the token array and gives a derivation
over the consumed interval. `Covers` identifies the endpoints of a span
with the first and last consumed tokens. For example, a type read from
lexed source always has a nonempty physical range.

```lean
module
import Silmaril.Logic.Lem.Surface.Parser.Types.Thms

open Silmaril.Logic.Lem.Surface Silmaril.Logic.Lem.Surface.Parser

example {fn src ts i t u} (hl : Lexer.tokenize fn src = .ok ts)
    (hp : ty.run ⟨ts,i⟩ = .ok (t,u)) :
    i < u.index ∧ u.index < ts.size ∧ t.span.start.offset < t.span.stop.offset ∧
      t.span.stop.offset ≤ src.utf8ByteSize :=
  let c := (ty_sound hp).2.1.covers
  ⟨c.1, c.bounds (Lexer.tokenize_stream hl)⟩
```

The grammar shares the lexer's `infixInfo` table. The
[converse theorems](../../../Silmaril/Logic/Lem/Surface/Parser/Boundary/Thms.lean)
cover every grammatical name and each path followed by a real token
other than a dot. `many_complete` lifts progress and success of a
separator and item through an arbitrary sequence with final lookahead.

For types, `TypeEnd ts j` requires EOF or a symbol other than
`.`, `(`, `_`, `*` or `->` at index `j`. This sufficient boundary
excludes continuations of a path, application, product or arrow.
The proof distinguishes length and type arguments through arbitrary
opening parentheses. `typeP_complete` allows any nesting budget
`n ≥ j - i`. `ty` supplies the remaining array size.
`ty_whole_iff` equates whole type parses and grammatical trees
given only successful tokenization. For example, the grammar
determines a unique located type even across different candidate
endpoints satisfying the boundary.

```lean
module
import Silmaril.Logic.Lem.Surface.Parser.Boundary.Thms

open Silmaril.Logic.Lem.Surface.Parser

example {ts i j k x y} (a : TypeSyntax ts .ty i x j) (b : TypeSyntax ts .ty i y k)
    (hj : TypeEnd ts j) (hk : TypeEnd ts k) : x = y ∧ j = k :=
  (ty_complete a hj).unique (ty_complete b hk)
```

Agreement with upstream conflict resolution remains a differential test.

### Patterns and binding heads

The [pattern grammar](../../../Silmaril/Logic/Lem/Surface/Parser/Patterns/Defs.lean)
follows [atomic patterns, application and cons][pats]. It also specifies
tuple and vector arities, record assignments, optional final semicolons,
aliases, type annotations, unit, literals and decimal offsets. The span
on each node covers the first through last terminal of its production.

The [pattern theorems](../../../Silmaril/Logic/Lem/Surface/Parser/Patterns/Thms.lean)
apply at any token index. On success, `pat_sound` derives the returned
tree and excludes another `::` at the stopping position. No input size
restriction or lexical filter is needed. The following proof rules out
a left-associated chain. Explicit grouping would give a `paren` node.

```lean
module
import Silmaril.Logic.Lem.Surface.Parser.Patterns.Thms

open Silmaril.Logic.Lem.Surface Parser

example {ts i j s t a b c} :
    ¬ Reads pat ts i ⟨s, .cons ⟨t, .cons a b⟩ c⟩ j := by
  intro h
  have hd := (pat_sound h).2.1
  cases hd with
  | pat hp => cases hp with | simple ha => cases ha
  | cons hp _ _ => cases hp with | simple ha => cases ha
```

`atomicPats_sound` requires at least one atomic parameter.
`binding_sound` lifts an arbitrary right-hand side grammar through
[Lem binding heads][letbind] when the expression parser obeys that
grammar. A bare, unqualified application with arguments binds a
function. A grouped or qualified head remains a value pattern.
Recursive clauses require a function name and at least one parameter.
The positive grammar alone does not enforce greedy name and argument
consumption. It does not establish typing, binding scope or equivalence
with OCaml error behavior.

The [converse](../../../Silmaril/Logic/Lem/Surface/Parser/Patterns/Complete/Thms.lean)
holds when `PatternEnd ts j` supplies EOF or a symbol other than
`.`, `+`, `_`, `(`, `<|`, `[`, `[|` or `::`. This rules out
continuations of a path, numeric pattern, application and cons.
The positive grammar and this context determine both the tree and the
endpoint. `pat_whole_iff` needs only successful tokenization.
`patternP_complete` accepts any nesting budget at least the interval
width. `atomicPats_complete` handles nonempty parameter sequences.
`binding_complete` requires a parser for the grammatical right-hand
side at its specified endpoint.

```lean
module
import Silmaril.Logic.Lem.Surface.Parser.Patterns.Complete.Thms

open Silmaril.Logic.Lem.Surface.Parser

example {ts i j p} (h : PatternSyntax ts .pat i p j)
    (arrow : SymbolAt ts j "->") : Reads (patternP (j-i) false) ts i p j :=
  patternP_complete h (Nat.le_refl _) (.inr ⟨_,arrow,by simp⟩)
```

### Expressions and precedence

The [expression grammar](../../../Silmaril/Logic/Lem/Surface/Parser/Expressions/Defs.lean)
models the [expression productions][exps] as located trees. An identifier
takes its entire dotted path. Parentheses can make a field selection
explicit, as in `(x).y`. Application associates to the left and takes
field expressions as arguments. Tuples have at least two components.
Branches, lambda parameters and quantifier binders are nonempty.
Quantified domains distinguish `IN` and `MEM`.

`InfixSyntax` constrains the two subtrees of each operator independently.
Both must bind at least as tightly as the root. Equal precedence is
allowed only on the associative side. `infix_tiers` proves that
`Lexer.infixInfo` assigns a uniform direction to each of its nine tiers.
From weakest to strongest, representative operators are `-->`, `||`,
`&&`, `=`, `@`, `::`, `+`, `*` and `**`. Tiers 4, 7 and 8 associate to
the left. A bare conditional, lambda, let or quantifier can occur only at
the right edge, outside record update bases and the right operands of
`>=` and its extensions. Grouping admits a fresh full expression.

The [soundness theorems](../../../Silmaril/Logic/Lem/Surface/Parser/Expressions/Thms.lean)
cover every successful `expr`, `fieldArgs` and `binding recFlag expr`
run. The expression theorem also rules out an infix continuation.

```lean
module
import Silmaril.Logic.Lem.Surface.Parser.Expressions.Thms

open Silmaril.Logic.Lem.Surface Silmaril.Logic.Lem.Surface.Parser

example {fn src ts i e u} (lex : Lexer.tokenize fn src = .ok ts)
    (parsed : expr.run ⟨ts,i⟩ = .ok (e,u)) :
    i < u.index ∧ e.span.start.offset < e.span.stop.offset ∧
      e.span.stop.offset ≤ src.utf8ByteSize := by
  have hc := (expr_sound parsed).2.1.covers
  exact ⟨hc.1, (hc.bounds (Lexer.tokenize_stream lex)).2⟩
```

The tree grammar shares the lexer's operator classification. Its judgments
do not use parser runs, budgets or a precedence-climbing algorithm.

The [converse](../../../Silmaril/Logic/Lem/Surface/Parser/Expressions/Complete/Thms.lean)
holds for **all** productions above. `expr_whole_iff` equates the exact
whole parse and a derivation on the tokens before EOF, given successful
lexing. At an interior endpoint, `ApplicationEnd` allows a real EOF
or a symbol outside [the field and application continuations](../../../Silmaril/Logic/Lem/Surface/Parser/Expressions/Complete/Defs.lean).
`ExprEnd` additionally excludes every infix operator. This is a sufficient
context, for example before `then`, `in`, `,`, `)`, `end` or `;;`.
`binding_expr_iff` applies the same boundary to a binding and its body.

`exprP_complete` allows a nesting budget at least the token width.
At threshold `p` with bare right-extending forms disabled, it allows
an operator weaker than `p` at the endpoint. This matters for record
construction, where the initial identifier must stop before `=`.
With right-extending forms enabled the theorem requires a full stop,
since the body of a conditional or lambda can consume weaker operators.
Every loop budget still comes from the remaining input size.

For instance, a tier-7 operator followed by a tier-8 operator on
arbitrary applications gives precisely `x + (y * z)` for `+` and `*`.
The grouping in this description denotes tree structure.

```lean
module
import Silmaril.Logic.Lem.Surface.Parser.Expressions.Complete.Thms

open Silmaril.Logic.Lem.Surface.Parser

example {ts i j k l x y z plus times}
    (a : ExprSyntax ts .app i x j) (u : OperatorAt ts j plus 7 false)
    (b : ExprSyntax ts .app (j+1) y k) (v : OperatorAt ts k times 8 false)
    (c : ExprSyntax ts .app (k+1) z l) (stop : ExprEnd ts l) :
    Reads expr ts i (binary plus x (binary times y z)) l :=
  expr_complete (.op (.bin u (by decide) (.app a)
    (.bin v (by decide) (.app b) (.app c)))) stop
```

Together with `Reads.unique`, this excludes any differently grouped
grammatical parse at an admissible boundary. The equivalence concerns
the Lean token grammar. Agreement with OCaml tokenization and grammar
conflicts, including malformed cases, is tested separately.

#### Comparing the grammar to ocamlyacc

[Precedence.Derives][precedence] interprets a supplied list of
[upstream productions][op-rules]. Each ordinary nonterminal ends in
an application. Its right-atomic counterpart ends in a bare conditional,
quantifier, lambda or local let. The list specifies both operand levels
and the result for each binary alternative. Only `ColonColon` builds a
cons node. The reference has no right-atomic alternative for `GtEq` or
`GtEqX`. Thus `x >= y + if c then p else q` is rejected, while
`x >= y = if c then p else q` has `x >= y` as its left subtree.

In the [theorem header][precedence-thms], `tiers` proves equivalence
to `InfixSyntax` for any application and right-atomic leaf relations,
arbitrary token arrays and levels 1 through 10. Level 10 denotes the
leaves. `terminal_spec` checks the binding power, associativity,
right-atomic permission and cons spelling. `reads_iff` and `unique`
give the exact tree and end at an `ExprEnd` boundary. `whole_iff`
requires only successful lexing of the expression.

The [replay][rule-check] translates rules 129–180 from `ocamlyacc -v`
and checks the constructor templates in `parser.mly`. It rejects shapes
the Lean grammar cannot represent. Lean's kernel checks equality of
the **ordered** extracted table with `Precedence.productions` and
specializes `reads_iff` to that table. It also checks terminal recovery
for 40 spellings traced by the original lexer. For all pairs of the
17 terminal classes, the test tries both parenthesizations using the
original productions. It compares the predicted whole assertion or
rejection with both parsers. The last operand is either a name or
a bare conditional.

For the [declaration cases][rule-check] the original parser trace
witnesses the winning action at all four conflicts.

| Lookahead | Action | Effect |
| --- | --- | --- |
| `]` after a relation witness clause | Shift | Close the header without a check clause. |
| `let` after a term representation's `=` | Shift | Parse a local let. Use `;;` to end an undefined representation before a let declaration. |
| `;` after `forall … . T 'a` | Reduce rule 22 | Read a constraint variable. A range and `=>` must follow. |
| `;` after `forall … . T ''n` | Reduce rule 23 | Same choice for a length variable. |

Parentheses around the type application in a relation header allow an
unconstrained scheme before `;`. Other controls check empty bodies,
misplaced selectors and separators. Explicit trees for a class inside
two modules check method order, inline status, the length parameter,
ASCII names, repeated and empty target lists, field representations
and an alias. This detects omissions shared by both projections.

The proofs use the Lean leaf relations and located symbol tokens.
The translation from the external grammar, OCaml action checks and
parser traces are executable checks. They do not verify ocamlyacc,
all OCaml actions or token classification on arbitrary source bytes.

[precedence]: ../../../Silmaril/Logic/Lem/Surface/Parser/Precedence/Defs.lean
[precedence-thms]: ../../../Silmaril/Logic/Lem/Surface/Parser/Precedence/Thms.lean
[rule-check]: ../../../tests/lem/grammar.py
[op-rules]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/parser.mly#L507-L647

### Whole module files

For any successful `parseFileNamed` call,
[`parseFileNamed_output`][module-thms] gives the original filename and
source, a nonempty list of declarations and the underlying lexer and
token parser runs. The [module grammar][module-defs] additionally covers
arbitrarily nested `module M = struct ... end`, module aliases, the five
forms of open/include/import with source paths or unrestricted backend
names, and unquantified `val` declarations with optional ASCII names.

`Parser.moduleFragment` tests symbol tokens against `moduleExclusions`.
It excludes other declaration keywords, `forall` and target filters.
Comments, escaped names and backtick strings cannot trigger the test.
It inspects neither the AST nor the parser result. With this check and
successful parsing, `parseFileNamed_modules` derives the returned tree
over **all** tokens before the unique EOF. It accounts for each matching
`end`, nonempty body, capitalized module name and optional `;;`.
`ModuleItem.range` excludes the separator from the declaration span.

```lean
module
import Silmaril.Logic.Lem.Surface.Parser.Modules.Thms

open Silmaril.Logic.Lem.Surface

example {fn src ts f} (lex : Lexer.tokenize fn src = .ok ts)
    (fragment : Parser.moduleFragment ts = true)
    (parsed : parseFileNamed fn src = .ok f) :
    f.decls.Pairwise (fun d e => d.span.stop.offset ≤ e.span.start.offset) :=
  (parseFileNamed_modules lex fragment parsed).2.2.2.modules_ordered (Lexer.tokenize_stream lex)
```

The same ordering theorem applies to each nested body. The [worked
example][module-test] proves success and fragment membership for
`module M = struct val x : v (1 + 2) ;; end import M`.
The [module][modules] and [file][file] productions specify syntax only.
Module resolution and typing remain outside the file theorems.

### Type definition groups

The [type declaration grammar](../../../Silmaril/Logic/Lem/Surface/Parser/TypeGroups/Defs.lean)
covers the [pinned productions for type bodies and groups](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/parser.mly#L1089-L1148).
Type and length parameters may be mixed. An optional name section keeps
the raw string spelling. A body may be opaque, a type abbreviation, a
nonempty record with an optional final semicolon, or a nonempty variant.
Stars separate constructor arguments. An argument containing a product
or arrow needs parentheses.

The leading bar matters. `type t = C` abbreviates a named type.
`type t = | C` declares one nullary constructor. Without a leading
bar, variants require multiple constructors or a constructor with
arguments. The following example works for any two grammatical names.

```lean
module
import Silmaril.Logic.Lem.Surface.Parser.TypeGroups.Thms

open Silmaril.Logic.Lem.Surface Silmaril.Logic.Lem.Surface.Parser

example {ts i j k t c} (ht : NameSyntax ts i t j)
    (eqn : SymbolAt ts j "=") (bar : SymbolAt ts (j+1) "|")
    (hc : NameSyntax ts (j+2) c k) (stop : TypeDefEnd ts k) :
    Reads typeDef ts i ⟨t,[],none,.variant [(c,[])]⟩ k := by
  apply typeDef_complete _ stop
  exact .decl ht .nil .none (.marked eqn bar ⟨_,[],k,rfl,.nullary hc,.nil⟩)
```

[`typeDef_sound`](../../../Silmaril/Logic/Lem/Surface/Parser/TypeGroups/Thms.lean)
needs no stopping hypothesis. For `typeDef_iff`, `TypeDefEnd` requires
`TypeEnd` and excludes `of`, `|`, `=` and `[` at the end of the
interval. These suffice to rule out continuations of the body or
header. Within a group, `and` supplies this boundary.

### Quantified specifications, classes and instances

[SchemeSyntax](../../../Silmaril/Logic/Lem/Surface/Parser/Schemes/Defs.lean)
covers the [five type scheme productions](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/parser.mly#L802-L883).
An explicit `forall` can bind any number of type and length parameters.
After the dot, class constraints and numeric ranges may occur separately
or together. Both lists use commas. A semicolon separates classes from
ranges. A nonempty constraint section ends with `=>`. Ranges use `=` or
`>=` between length expressions.

For an unconstrained quantified scheme, `ConstraintsSyntax.bare`
excludes `ClassPrefix`. A path followed by one variable and then a
comma, semicolon or `=>` starts a class constraint. Thus `forall 'a .
M.C 'a` at EOF has an applied type as its body, while `forall 'a .
M.C 'a => 'a` has one class constraint. The guard depends on the
surrounding tokens, which matters for embedded schemes.

[`scheme_iff`](../../../Silmaril/Logic/Lem/Surface/Parser/Schemes/Thms.lean)
uses the same `TypeEnd` boundary as `ty`. For example, a nonempty
grammatical list of class constraints suffices to select that reading.

```lean
module
import Silmaril.Logic.Lem.Surface.Parser.Schemes.Thms

open Silmaril.Logic.Lem.Surface Silmaril.Logic.Lem.Surface.Parser

example {ts i j k l ps cs t}
    (hf : SymbolAt ts i "forall") (hp : Series Eq (ParamSyntax ts) (i+1) ps j)
    (dot : SymbolAt ts j ".") (hc : Separated ts "," (ClassSyntax ts false) (j+1) cs k)
    (arrow : SymbolAt ts k "=>") (body : TypeSyntax ts .ty (k+1) t l) (stop : TypeEnd ts l) :
    Reads scheme ts i ⟨some ⟨ps,cs,[]⟩,t⟩ l :=
  scheme_complete (.body (.explicit hf hp dot (.classes hc arrow)) body) stop
```

A class has one parameter and at least one method. Methods accept
target filters, optional ASCII names and unquantified types. An
instance can be ordinary or default. Its class constraints require
type variables and it has no range constraints. Its argument may be
a full type or a length expression. `instanceArg_iff` applies at
the closing parenthesis. The nonempty value list ends at the matching
`end`. Class and instance bodies have no `;;` separators.

### Inductive relation groups

The [relation grammar](../../../Silmaril/Logic/Lem/Surface/Parser/Relations/Defs.lean)
follows the [pinned relation names and clauses](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/parser.mly#L742-L800).
After `indreln` and optional targets come two nonempty groups.
Within each group, `and` separates the members. Brackets delimit
each header. A header contains a name and a scheme, with optional
witness, check and typed function declarations. A function list
cannot end in a semicolon. In a quantified header such as
`[r : forall 'a . C 'a]`, inserting a semicolon before the closing
bracket triggers the class constraint reading and requires a range
and `=>`. Both parsers reject the resulting incomplete header.

Each rule binds zero or more plain or typed names after `forall`.
A full expression before `==>` is the premise. The conclusion is a
name followed by zero or more field expressions. For example, in
`rr : forall (x:t) y. f x = y ==> r (f x) y`, the conclusion has
two arguments. [The uniqueness theorems](../../../Silmaril/Logic/Lem/Surface/Parser/Relations/Thms.lean)
give equality of both the AST and the ending index. A header needs
no external delimiter. A rule needs `ApplicationEnd` after its
arguments. It cannot both terminate before `and` and extend to `end`.

```lean
module
import Silmaril.Logic.Lem.Surface.Parser.Relations.Thms

open Silmaril.Logic.Lem.Surface Silmaril.Logic.Lem.Surface.Parser

example {ts i j k x y} (h : RuleSyntax ts i x j) (g : RuleSyntax ts i y k)
    (hj : SymbolAt ts j "and") (hk : SymbolAt ts k "end") : False := by
  obtain ⟨_,rfl⟩ := h.unique g (.inr ⟨_,hj,by decide⟩) (.inr ⟨_,hk,by decide⟩)
  exact Delimited.exclude (show Delimited ts j ["end"] from .inr ⟨_,hj,by decide⟩) (by simp) hk
```

These results cover binder syntax. They do not check that relation
names resolve or that the recursive clauses define a valid relation.

### Declaration directives

The [directive grammar](../../../Silmaril/Logic/Lem/Surface/Parser/Directives/Defs.lean)
covers the [pinned alternatives of `declare`](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/parser.mly#L882-L1018).
A term or type representation and a sort list take exactly one target.
Flags have no target. Renaming, ASCII representations, messages,
termination arguments and pattern matching take a target filter.
Term representations distinguish an expression, a backend operator,
a special format with field arguments, and an undefined replacement.
Fixity requires a decimal priority at most `maxOCamlInt` when explicit.
A term parameter is a plain name token. A type parameter can be a type
or length variable.

With an empty replacement, the next token matters. A following `let`
starts an expression and requires `in`. To introduce a separate
declaration there, use `;;`. For example, `declare hol target_rep
function f = ;; let y = 1` is grammatical. Removing `;;` makes it
incomplete. The `TermRepSyntax.undefined` production excludes that
immediate `let` continuation. The forward theorem establishes this
for actual parses even without an external stopping assumption.

```lean
module
import Silmaril.Logic.Lem.Surface.Parser.Directives.Thms

open Silmaril.Logic.Lem.Surface Silmaril.Logic.Lem.Surface.Parser

example {ts i j t c p ps} (h : Reads directive ts i (.termRep t c p ps .undefined) j) :
    ¬ SymbolAt ts j "let" := by
  cases (directive_sound h).2 with
  | filtered _ hd => cases hd
  | single _ hd =>
    cases hd with
    | termRep _ _ _ _ _ rep => cases rep with | undefined hn => exact hn
```

[`directive_sound`](../../../Silmaril/Logic/Lem/Surface/Parser/Directives/Thms.lean)
applies to any successful run starting just after `declare`.
`directive_iff` needs `DirectiveEnd` at the stopping index. It
combines `TypeEnd` and `ExprEnd` and excludes `infix`, `special`,
`forall`, `exists`, `if` and `fun`. This bounds the lists, optional
eliminator path and replacement. The grammar describes the directive
tree without executing backend code.

### Mixed files and whole-source equivalence

The [program grammar](../../../Silmaril/Logic/Lem/Surface/Parser/Program/Defs.lean)
extends `ModuleItem` with quantified specifications, type groups,
classes, instances, inductive relations, directives, four [value definitions][values], the
three claim keywords, and [target restrictions][targets] on values,
claims and backend imports. New forms can occur throughout nested
modules. Source imports still take paths. Positive target lists can be
empty, exclusions must be nonempty, and neither accepts a trailing
semicolon. Recursive clauses have a name, at least one parameter and
an optional result type. Every clause except the last stops before
`and`. Bodies admit all the expression productions.

The [source theorems](../../../Silmaril/Logic/Lem/Surface/Parser/Source/Thms.lean)
start with arbitrary filename, source text and candidate file.
`parseFileNamed_source_iff` equates success with matching filename and
source, a nonempty declaration list, and a `ScanSyntax` derivation of
tokens admitting that exact tree through EOF. Neither a lexing nor
a parsing premise appears in the grammar. `parseFileNamed_rejected_iff`
distinguishes lexical failure from a valid stream with no complete
nonempty derivation. `parseFileNamed_lex_error` propagates the exact
lexical diagnostic. `Parser.Covers.slice` applies to every covered
token interval. `parseFileNamed_decl_slice` specializes it to top-level
declarations, excluding optional trailing separators.

The [file theorems](../../../Silmaril/Logic/Lem/Surface/Parser/Program/Thms.lean)
cover every declaration constructor.

- `parseFileNamed_grammar` has no hypotheses. Success on a candidate
  file is equivalent to matching filename and source, a nonempty
  declaration list, and successful lexing into a stream admitting
  exactly that list over all tokens before EOF.
- Given successful lexing, `parseFileNamed_iff` states the equivalence
  for those tokens. `parseFileNamed_complete` constructs the result
  from the grammatical list. The proof bounds nesting by the token
  width. Declaration keywords, `;;`, `end` and EOF supply the
  stopping contexts. There is no constructor filter, parser premise
  or external fuel in the converse.
- On the same lexing hypothesis, `parseFileNamed_error_iff` equates
  rejection with the absence of **any** nonempty whole-file
  derivation. It does not specify the diagnostic or its position.

The examples prove source order for any successful file and rejection
of any lexed file consisting of EOF alone, including files containing
only whitespace and comments.

```lean
module
import Silmaril.Logic.Lem.Surface.Parser.Program.Thms

open Silmaril.Logic.Lem.Surface Silmaril.Logic.Lem.Surface.Parser

example {fn src f} (h : parseFileNamed fn src = .ok f) :
    f.decls.Pairwise (fun d e => d.span.stop.offset ≤ e.span.start.offset) := by
  obtain ⟨_,_,_,ts,lex,items⟩ := parseFileNamed_grammar.mp h
  exact items.program_ordered (Lexer.tokenize_stream lex)

example {fn src ts} (lex : Lexer.tokenize fn src = .ok ts) (onlyEOF : ts.size = 1) :
    ∃ d, parseFileNamed fn src = .error d := by
  apply (parseFileNamed_error_iff lex).mpr
  rintro ⟨ds,hn,items⟩
  cases ds with
  | nil => contradiction
  | cons x xs =>
    obtain ⟨a,b,_,hb,h⟩ := items.program_member (d := x) (by simp)
    obtain ⟨j,hc,hsep⟩ := h.range
    have := hc.1
    rcases hsep with e | ⟨_,e⟩ <;> omega
```

Two complete grammatical candidates for the same lexed source must
agree on every constructor, name and source range.

```lean
module
import Silmaril.Logic.Lem.Surface.Parser.Program.Thms

open Silmaril.Logic.Lem.Surface Silmaril.Logic.Lem.Surface.Parser

example {fn src ts xs ys} (hl : Lexer.tokenize fn src = .ok ts)
    (hx : Series Eq (ProgramItem ts) 0 xs (ts.size-1)) (nx : xs ≠ [])
    (hy : Series Eq (ProgramItem ts) 0 ys (ts.size-1)) (ny : ys ≠ []) : xs = ys := by
  have eq := (parseFileNamed_complete hl hx nx).symm.trans (parseFileNamed_complete hl hy ny)
  exact congrArg File.decls (Except.ok.inj eq)
```

The [identity function example][module-test] derives every token and
the located AST of `let f x = x` without evaluating either scanner or
parser. `Series.program_ordered` gives source order for every
grammatical block in a lexed file. The earlier `file_program` and
`parseFileNamed_program_iff` still accept a proof of the directive-free
`ProgramDecl` restriction. `parseFileNamed_modules_iff` retains the
original module-only judgment and symbol filter.

The equivalence uses the Lean grammars, including their classification
tables and stopping rules. The [infix correspondence](#comparing-the-grammar-to-ocamlyacc)
covers both families of precedence productions. Formal equivalence with the
OCaml lexer, parser conflict decisions and UTF-8 validator remains open.
The differential suite measures agreement on the inputs above.

## C1 status of numbered file derivations

**Every successful ordinary parse has a numbered derivation of its
exact located tree.** The theorem applies to arbitrary strings, mixed
declarations and nested modules. There is no fragment, supplied trace
or additional fuel hypothesis.

Use [`parseCertified`][cert-thms] for a proof-carrying result.
It calls `parseFileNamed` once. The proof is erased in compiled code.
`parseCertified_erase` preserves the original tree on success and
the original diagnostic on failure. To certify an existing result, apply
`parseFileNamed_selected_iff` or `parseFileNamed_builds` directly.

```lean
module
import Silmaril.Logic.Lem.Surface.Parser.Certificate.Thms
meta import Silmaril.Logic.Lem.Surface.Parser.Certificate.Thms

open Silmaril.Logic.Lem.Surface Parser.Certificate

#guard (parseCertified "mix.lem"
  "module M = struct val f : forall 'a. 'a -> 'a let f x = x end").toOption.isSome

example {name text f} (h : parseFileNamed name text = .ok f) :
    ∃ ts : Array Lexer.Token, Lexer.ScanSyntax {file := name} .adjacent text.toList (.ok ts.toList) ∧
      Builds grammar ts ["file"] 0 [.decls f.decls] ts.size ∧ Generates grammar ts ["file"] 0 ts.size :=
  parseFileNamed_builds h
```

For linked files, import [`Elaboration.Grammar.Thms`][cert-linked].
`SourceDevelopment.numbered` and `SourceDevelopmentWith.numbered`
recover the syntax evidence in **input order** from the stored parse
equation. `parseSources_recorded_iff` also takes a checked grammar
partition. The [linked example][cert-linked-test] obtains numbered
syntax, shallow computation and internal HOL transfer for the same
development, with the importing file supplied first.

Clients with explicit traces can use [Certificate.Defs][certificate].
The decoder takes postorder shifts (0) and numbered reductions (1–376).
It builds a forest recording only shifts, production numbers and child
boundaries. Neither the decoder nor the trace producer is a proof premise.
`replay` follows the forest by structural recursion. It checks the expected
symbol, consumes the next original token on a shift and interprets each
reduction on the values of its exact RHS. The [table][cert-table] reuses the
infix grammar above. It also checks prefix spacing, module capitalization,
instance constraints, target names and the precedence bound. The final rule
consumes EOF. The original tree is never printed back into tokens.

| Boundary | Proved | Remaining gap |
| --- | --- | --- |
| Text to tokens | `Lexer.tokenize_iff` gives a unique `ScanSyntax` outcome including gaps and locations. [`tokenize_ok_iff`](#longest-match-and-terminal-priority) gives longest matches across forms, with a payload round trip and ordered terminal priority. | The grammar is over Lean strings. The external lexer generator, byte validator and diagnostic positions are outside this theorem. |
| Numbered grammar to tree | `replay_exists_iff` characterizes every `Builds` forest. `Builds.generates` erases actions to leftmost context-free rewriting. `Generates.bounds` rules out consuming past the array. `check_decls_iff` excludes every unequal tree for fixed text, filename and successful witness. | The Lean actions describe the **Surface** tree. The raw OCaml AST also retains trivia, separators and additional locations. Agreement of all OCaml actions with this interpretation is open. |
| Ordinary parser to numbered grammar | `parse_certificate_iff` proves that a witness certifying the **selected** tree exists exactly when ordinary parsing succeeds with that tree. `parseFileNamed_builds` derives both `Builds` and its context-free erasure. | This proves existence in `Prop`. It does not emit a shift/reduce trace or predict the LR automaton's choice of witness. |
| Mixed files | `parseFileNamed_selected_iff` characterizes selection independently by `ScanSyntax`, `ProgramItem` and `Builds` over the **same** token array and tree. `selected_iff` excludes every unequal candidate for any witness. | Removing the selection constraints would admit inputs rejected by the parser. Equivalence with ocamlyacc conflict resolution remains open. |

The proof translates syntax on contiguous token intervals.
`type_builds`, `scheme_builds` and `typeDef_builds` cover every type,
quantification and type definition. For arbitrary arrays, `expr_builds`,
`field_builds`, `pattern_builds` and `Item.ofProgram` require the
absence of a unit literal token. `no_unit_token` discharges this
condition for every `ScanSyntax` success. Unit uses two shifts. The
expression proof embeds the precedence productions with justified operands
and distinguishes a dotted identifier from an atomic expression followed by
field selection. `program_builds` translates every declaration, including
classes, instances, inductive relations and target directives. Module
bodies use the same induction. `file_builds` accounts for separators
and the final EOF shift.

There is no additional replay fuel. The ordinary parser's input-derived
bounds are accounted for by `parseFileNamed_source_iff`. The
[regressions][cert-tests] separate grammar derivability from parser selection.
For `declare hol target_rep function f = let x = true`, an empty reduction
at rule 286 permits two declarations. The reference shifts `Let_` and
expects `in`. `Certificate.parse` rejects this input because the ordinary
parser rejects it. A [kernel proof](../../../tests/lem/Conflict.lean)
exhibits a located file accepted by `check` on these bytes and proves
that **every** witness fails with `Certificate.parse` on the same input.
To end the directive before `let`, insert `;;`.

The [source partition][cert-mly] checks the ordered table **directly
against the grammar file**. The [generator][mly-script] checks the SHA-256
above and proposes 127 groups. Lean reads the original 32,833 bytes with
`include_str`. It checks the `%start file` line, the first `%%`, each
heading, RHS, action boundary and whitespace field, and equality with the
entire original string. The pinned production section uses one space
between symbols and no nested braces, escapes or comments in actions.
Other header content is retained verbatim. This format is specific to the
pin. The [controls][mly-tests] include moving a symbol to a whitespace
field while leaving the text identical.

[`Mly.Records.checked`][mly-thms] takes this partition proof and a
successful file check. It gives the same located tree under the rows of
the source document. For each number used by the witness it also gives
the source production and its OCaml action text, plus an instance of the
Surface action on grammatical children from a bounded interval of the
original tokens. Finding the same action text does not verify what the
OCaml code computes. File I/O, the hash check and the interpretation of
the header by ocamlyacc remain external.

`Mly.Records.parsed` derives the same guarantee from **ordinary parser
success alone** given the partition. `Mly.Records.selected_iff`
specializes both grammars to the source rows. Run the following without
OCaml or any reduction trace. Omit the argument to fetch the pin online.

```sh
python3 -B tests/lem/mly.py /path/to/lem
lake build --wfail +Silmaril.Logic.Lem.Elaboration.Grammar.Tests
```

The kernel checks complete originals [`types.lem`][cert-types] and
[`do_notation.lem`][cert-do] directly against these rows. In each, a
candidate changing `open import` to `import` with all source bytes,
paths and spans unchanged fails the selection judgment.

`file_rule` proves the 369-rule **upper bound** for any successfully
reconstructed file. The two disabled literal actions always fail.
A kernel check of the table shows that expanding a symbol outside the two
disconnected backend-list nonterminals never introduces either of them.
Successful traces supply the positive coverage evidence.

Independently, the [replay script][cert-script] extracts ordered LHS/RHS pairs from the
pinned `ocamlyacc -v` output. Lean checks the entire table by definitional
equality and transports the tree and erasure theorems to the extracted
array. This second comparison uses the external OCaml tools.
Executable checks consumed **879,190** shifts and reductions for **858**
accepted inputs, including all 73 accepted original files. They match every
field and span of the original **Lean** tree and exercise all 369 reachable
rules. Rejected inputs have no successful reference trace.

Separately, the script uses [`lem_file`][cert-replay] and kernel conversion
on five complete pinned originals (`coq_backend_skips`, `let_rec`,
`classes3`, `indreln2` and `pervasives`) and one nested module example.
Each proof checks the literal source, scanned tokens, selected AST and
numbered reconstruction. The remaining executable checks do not generate
individual kernel proofs. The [axiom audit and mutation tests][cert-tests]
also exercise incorrect numbers, delimiters, inner method fields, type
order, aliases, locations, literals and trailing input.

These are syntax guarantees. For example, the name-section string of a
type is preserved even when it uses an unsupported OCaml Str expression.
An opaque type still requires an interpretation. The syntax proof permits
recursive type positions beyond those justified by the datatype adapter
and imposes no class-instance or exhaustiveness checks. [Elaboration
coverage](lem-coverage.md) tracks these boundaries and the separate
obligations for tuple grouping and target-dependent meanings.

[certificate]: ../../../Silmaril/Logic/Lem/Surface/Parser/Certificate/Defs.lean
[cert-linked]: ../../../Silmaril/Logic/Lem/Elaboration/Grammar/Thms.lean
[cert-linked-test]: ../../../Silmaril/Logic/Lem/Elaboration/Grammar/Tests.lean
[cert-types]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/tests/backends/types.lem
[cert-do]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/tests/ident_backend/do_notation.lem
[cert-mly]: ../../../Silmaril/Logic/Lem/Surface/Parser/Certificate/Mly/Defs.lean
[mly-thms]: ../../../Silmaril/Logic/Lem/Surface/Parser/Certificate/Mly/Thms.lean
[mly-script]: ../../../tests/lem/mly.py
[mly-tests]: ../../../Silmaril/Logic/Lem/Surface/Parser/Certificate/Mly/Tests.lean
[cert-thms]: ../../../Silmaril/Logic/Lem/Surface/Parser/Certificate/Thms.lean
[cert-table]: ../../../Silmaril/Logic/Lem/Surface/Parser/Certificate/Table.lean
[cert-tags]: ../../../Silmaril/Logic/Lem/Surface/Parser/Certificate/Terminals.lean
[cert-tests]: ../../../Silmaril/Logic/Lem/Surface/Parser/Certificate/Tests.lean
[cert-script]: ../../../tests/lem/certificates.py
[cert-replay]: ../../../Silmaril/Logic/Lem/Shallow/Replay.lean

## Handoff to linking and elaboration

[`File.mem_imports_iff`](../../../Silmaril/Logic/Lem/Surface/Thms.lean) holds
for every file and path without a well-formedness hypothesis. Membership in
`File.imports` is equivalent to occurrence in the paths of a top-level
source `import`, `open import` or `include import`. The function follows
[`Ast_util.get_imported_modules`][imports] and preserves order and duplicates.

The [source linker](lem-elaboration.md) uses [Lem's filename convention][deps]
to schedule the supplied files. It resolves complete import paths and module
scopes, checks active declarations and constructs a [typed development](lem-core.md#interface-to-a-linker).
Its coverage guide lists the supported subset and diagnostics.

The parser supplies no typing, proof of a source claim, or institutional
soundness result. Source assertions and theorems are data.

[lem]: https://github.com/rems-project/lem/tree/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd
[manual]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/doc/built-doc/lem-manual.html
[lex]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/lexer.mll
[grammar]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/parser.mly
[ast]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/ast.ml
[fixture]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/tests/backends/let_rec.lem
[errors]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/tests/type_errors/tester.ml
[imports]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/ast_util.ml
[deps]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/module_dependencies.ml
[nexp]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/parser.mly#L293-L311
[types]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/parser.mly#L186-L291
[module-thms]: ../../../Silmaril/Logic/Lem/Surface/Parser/Modules/Thms.lean
[module-defs]: ../../../Silmaril/Logic/Lem/Surface/Parser/Modules/Defs.lean
[module-test]: ../../../Silmaril/Proofs/Logic/Lem/Surface/Parser/Examples.lean
[modules]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/parser.mly#L1047-L1074
[file]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/parser.mly#L1189-L1205
[str-rules]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/lexer.mll#L276-L291
[unescaped]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/util.ml#L485
[literal-thms]: ../../../Silmaril/Logic/Lem/Surface/Parser/Literals/Thms.lean
[pats]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/parser.mly#L341-L425
[letbind]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/parser.mly#L721-L739
[exps]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/parser.mly#L431-L720
[values]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/parser.mly#L1020-L1046
[targets]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/parser.mly#L890-L912
