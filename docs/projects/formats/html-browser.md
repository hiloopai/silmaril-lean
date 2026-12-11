# Browser HTML parsing

`Silmaril.Parse.Html.Browser` parses HTML as the WHATWG HTML Living Standard
specifies for browsers, on a stated subset, and repairs misnested input with the
standard's algorithms. It lives in the `Parse` region, imports only Lean core,
and leaves the bounded fragment parser `Silmaril.Parse.Html` unchanged.

**It is not a full browser parser.** Inputs outside the subset get an explicit
`unsupported` outcome. Agreement with the pinned fixtures is a claim about the
named cases and this implementation, not about every browser.

## Pins

| What | Pin |
|---|---|
| Standard | WHATWG HTML, commit snapshot [`64e7a72`](https://html.spec.whatwg.org/commit-snapshots/64e7a7220b68a4eb36b7506272b67b737f7b4de0/) (2026-12-07), §13.2 "Parsing HTML documents"; `references.bib` key `whatwg-html-64e7a72` records the page's SHA-256 |
| Fixtures | html5lib tree-construction `.dat` files in web-platform-tests [`82a2575`](https://github.com/web-platform-tests/wpt/tree/82a2575035700f90c46bdb9cbea4db20a53ac150/html/syntax/parsing/resources) (they moved there from html5lib-tests in 2026); see [the harness](../../../tests/parse/html-browser-conformance/README.md) |

## Modules

| Module | Stage | Contents |
|---|---|---|
| `Parse.Html.Browser.Tokenize.Defs` / `Thms` | tokenization (§13.2.3.5, §13.2.5) | `Token`, `Unsupported`, `tokenize`; kernel-checked tokenizer examples |
| `Parse.Html.Browser.Defs` / `Thms` | tree construction (§13.2.6, §13.2.8) | `Node`, `Document`, `NormalizedDocument`, `InputContext`, `Outcome`, `Rejection`, `Repair`, `parseInput`, `parseInputWith`, `parseDocument`, `parseFragment`, `parseBytes`; kernel-checked repair examples |
| `Parse.Html.Browser.Conformance.Defs` / `Tests` | fixtures | html5lib `#document` rendering (`dump`), `.dat` reader, verdicts; 203 vendored cases checked in every build |

## API

```lean
abbrev NormalizedDocument := Browser.Document          -- children of Document / context element
inductive InputContext | document | fragment (contextElement : String)
inductive Outcome (α) | parsed (value : α) | unsupported (reason : Unsupported) | rejected (reason : Rejection)
def parseInput (context : InputContext) (input : String) : Outcome NormalizedDocument
def parseBytes (context : InputContext) (bytes : ByteArray) : Outcome NormalizedDocument
```

These are the names proposed earlier for this lane (`NormalizedDocument :=
Browser.Document`, `parseInput` taking a document or fragment context,
unsupported separate from rejection), with two additions: `parseInputWith`
takes a `Repair`, and `parseBytes` takes UTF-8 bytes. The three outcomes are:

* `parsed d`: the tree the standard builds. Element names are ASCII lowercase.
  Attributes keep source order, and the first occurrence of each name wins.
  Adjacent text is merged. Every element is in the HTML namespace. For a fragment,
  `d.children` holds the context element's children.
* `unsupported r`: the input reaches a feature this parser does not model. A
  browser would still build a tree. `r` names the feature: `rawText`,
  `foreignContent`, `table`, `select`, `template`, `frameset`,
  `fragmentContext`, `processingInstruction`, `namedCharacterReference`,
  `doctypeIdentifier`, or `encodingReplacement`.
* `rejected r`: the input is outside the parser's own contract. Today the only
  case is `resourceBound`, an internal step bound that no fixture reaches.

## Repair: standard and simplified

`parseInput` uses `Repair.standard`. That is the list of active formatting
elements with the Noah's Ark clause, its reconstruction, and the adoption agency
algorithm: outer loop 8, inner counter 3, bookmark, furthest block, and common
ancestor. There is no parser sanitizer configuration. Foster parenting cannot
occur because `table` is unsupported. `Repair.closeToMatch` is a named
simplification and **not** the standard. Formatting elements are ordinary
elements there, and their end tags take the "any other end tag" steps. The two
are kept apart in proofs. For example, `closeToMatch_ne_standard_furthest_block`
shows that they differ on `<b>1<p>2</b>3`, and `closeToMatch_agrees_well_nested`
shows that they agree on one well-nested input. The conformance run marks 78
passing fixtures as `repair-sensitive`: on those cases the simplified repair
gives the wrong tree.

## Coverage

Counts are over the 1,973 tree-construction cases at the pinned commit (`make
html-browser-conformance`, `expected-summary.txt`). No supported case produces a
different tree.

| Area | Status | Fixture verdicts |
|---|---|---|
| Implied `html`, `head`, `body`; "initial" through "after head", "after body", "after after body" | supported | |
| "in body": blocks, `p` closing, headings, lists, `dd`/`dt`, `form` pointer, `button`, ruby, `option`/`optgroup` outside `select`, void elements, `image`, ignored table-part tags, "any other end tag" | supported | |
| Active formatting elements, Noah's Ark, reconstruction, adoption agency | supported (standard) | 78 repair-sensitive passes |
| `applet`/`marquee`/`object` markers | supported | |
| Tokenizer: tags, attributes, comments, bogus comments, DOCTYPE name, CR/LF, NUL, numeric references | supported | |
| Fragments whose context resets to "in body" with the data state | supported | |
| **Total passing** | | **603** |
| Raw text, RCDATA, script data, PLAINTEXT (`script`, `style`, `title`, `textarea`, `xmp`, `iframe`, `noembed`, `noframes`, `noscript`, `plaintext`) | unsupported | 340 |
| Tables and foster parenting | unsupported | 215 |
| Fragment contexts that are tables, `select`, `template`, `html`, `frameset`, raw-text or foreign elements | unsupported | 188 |
| Foreign content (`svg`, `math`) | unsupported | 181 |
| Processing instructions (`<?`) | unsupported | 123 |
| `template` | unsupported | 92 |
| `frameset` | unsupported | 85 |
| `select` | unsupported | 58 |
| Named character references other than `&amp; &lt; &gt; &quot; &apos; &nbsp;` with `;` | unsupported | 44 |
| DOCTYPE public/system identifiers | unsupported | 30 |
| Scripting (`#script-on` cases) | not modelled | 14 skipped |
| Quirks mode | not tracked (affects only `table` in the supported subset) | |
| Parse-error reporting | not reported | |
| Encoding sniffing and decoding with replacement | not modelled; invalid UTF-8 is `unsupported .encodingReplacement` | |

## Next stages

Each of these can land on its own. Each one moves fixtures from `unsupported` to
`pass` and updates `expected-summary.txt`.

1. The full named character reference table (`entities.json` at the pinned snapshot).
2. RCDATA, RAWTEXT, and script data tokenizer states with the "text" insertion
   mode: `title`, `textarea`, `style`, `xmp`, `iframe`, `noembed`, `noframes`, and
   `script` without execution.
3. Tables: the "in table" family of insertion modes, foster parenting, and table
   fragment contexts.
4. Processing instructions, as specified at the pinned snapshot.
5. Foreign content: SVG and MathML namespaces, attribute adjustment, and CDATA.
6. `template`, `select`, `frameset`, DOCTYPE identifiers, and quirks mode.

## Relation to other markup parsers

Comparing this parser with the bounded HTML parser and the XML parser is follow-up
work for the `Markup` leaf region ([#9520](https://github.com/hiloopai/silmaril-lean/pull/9520)):
a common comparison projection, lattice relations, and a justified portable
agreement subset. That code does not belong in this `Parse`-only topic, and
`Formats` must not import it. The XML/XHTML lane
([#9543](https://github.com/hiloopai/silmaril-lean/pull/9543)) can depend on the
stable names `Silmaril.Parse.Html.Browser.NormalizedDocument`, `parseInput`,
`InputContext`, `Outcome`, `Unsupported`, and `Rejection`.
