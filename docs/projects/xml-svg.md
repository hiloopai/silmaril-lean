# XML and SVG documents

`Silmaril.Formats.Xml` reads bytes into namespace-well-formed XML 1.0 documents.
`Silmaril.Formats.Svg` reads those documents into an SVG document tree. Both are
syntax layers. Nothing is retrieved over the network, no entity is expanded,
and SVG is not given any rendering or DOM semantics.

## Authorities

| Key | Document | Pin |
| --- | --- | --- |
| `w3c-xml-10-5e-20081126` | Extensible Markup Language (XML) 1.0 (Fifth Edition), W3C Recommendation 26 November 2008, <https://www.w3.org/TR/2008/REC-xml-20081126/> | SHA-256 `f58a4b9e1e5b8bac13fb55c4e5c7c8c5e2c176aa45ee68e2f1ab2498511927ec` |
| `w3c-xml-names-10-3e-20091208` | Namespaces in XML 1.0 (Third Edition), W3C Recommendation 8 December 2009, <https://www.w3.org/TR/2009/REC-xml-names-20091208/> | SHA-256 `b4a649e5fdab9852d68eca21442481599164949bcdee5549f2ec7e38fb3cd3a8` |
| `w3c-svg-2-20261006` | Scalable Vector Graphics (SVG) 2, W3C Candidate Recommendation 6 October 2026, <https://www.w3.org/TR/2026/CR-SVG2-20261006/> | SHA-256 `14b38cf7…` (index), `0d8ecc8a…` (`eltindex.html`, Appendix F), `66fbee96…` (`struct.html`); full digests in [references.bib](../../references.bib) |

All three were retrieved on 2026-12-07. Production numbers `[n]` in the Lean
sources refer to XML 1.0. `SVG elementNames` is Appendix F of the SVG 2 snapshot
(63 elements).

## Modules

| Module | Contents |
| --- | --- |
| `Silmaril.Formats.Xml.Syntax.Defs` | `Document`, `Element`, `Node`, `Attribute`, `QName`, `ExpandedName`, `NamespaceDecl`, `Doctype`, `XmlDecl`; `ErrorKind`; `Limits` |
| `Silmaril.Formats.Xml.Parser.Defs` | Character classes `[2]`–`[13]`, the raw parser (well-formedness), namespace processing, `parseChars` |
| `Silmaril.Formats.Xml.Defs` | Decoding, `parseWithError`, `parse? : Bytes → Option Document` |
| `Silmaril.Formats.Svg.Syntax.Defs` | `Svg.Document`, `Element`, `Node` (SVG element / foreign XML subtree / text), `Attribute` classified by namespace, `elementNames` |
| `Silmaril.Formats.Svg.Defs` | `ofXml`, `parseWithError`, `parse? : Bytes → Option Svg.Document` |
| `Silmaril.Formats.Xml.Adapter.Defs` | `xmlParserObj`, `svgParserObj` (objects of `Silmaril.Formats.Parser.ParserObj`), `svgOfXml`, the namespace-free projection `plainOf` and its `PlainFragment` |
| `Silmaril.Formats.Xml.Codec.Defs` | Bytes and text carriers (`documentBytes`, `documentText`, `textBytes`), fragments (`fragmentBytes`, `fragmentText`), the UTF-8 baseline `Utf8Baseline`, the normalization `normalize`, syntax and normalized PERs, `PerObj` objects |
| `…Thms`, `…Tests` | Proved facts and kernel-checked examples; executable tests |

Each `parse?` enters the relational bytes-to-AST interface
`Silmaril.Formats.Parser` as the graph relation `fun bytes ast => parse? bytes = some ast`
(`Silmaril.Formats.Xml.Adapter`). Its `Thms` prove that acceptance is exactly
`parseWithError … = .ok _`, that every reported error is a rejection, that the
relations are functional, that the SVG relation is exactly the relational image
of the XML relation along `svgOfXml` (SVG is read as XML, separately from any
HTML parsing), and that the plain projection is a parser morphism exact on
accepted inputs. The adapter does not import HTML.

## Structural XML events

[Xml.Sax](../../Silmaril/Formats/Xml/Sax/Defs.lean) represents a fragment as
an ordered list of start, stop and leaf events. Starts carry the namespace
declarations and attributes in AST order. Stops repeat both the qualified
and expanded names. Text, CDATA, comments and processing instructions retain
their individual node boundaries, including empty or adjacent text nodes.
A document stream adds the optional declaration and doctype in an envelope
because the AST does not record where the doctype occurred among prolog nodes.

`Shape.step` checks nesting and exact name pairs using a stack. In document
mode it permits only comments and processing instructions around a single root.
`Shape.finish` checks for a missing root or an unclosed element at EOF.
Fragment mode permits any forest, including the empty one. Neither check
constructs a tree. `read` and `readFragment` check first, then reconstruct.
These structural checks trust the payloads. They do not validate spelling,
namespace bindings, attribute uniqueness, metadata or XML characters.

The [equivalences](../../Silmaril/Formats/Xml/Sax/Thms.lean) prove both
inverses for all forests and for documents with only comments and processing
instructions in the prolog and epilog. The stream predicates are defined by
the stack check independently of emission and reconstruction. Splitting text
changes the syntax tree as well as the event list. The laws concern ASTs and
events, with no claim about preserving source bytes or retrieving a DTD.

Check the proofs and [examples](../../Silmaril/Formats/Xml/Sax/Examples.lean)
with `lake build --wfail +Silmaril.Formats.Xml.Sax.Examples`.

### Incremental namespace resolution

[Xml.Sax.consume](../../Silmaril/Formats/Xml/Sax/Token/Defs.lean) takes one
normalized token and emits one event. Starts use the existing resolver on the
tag with no children. Each frame retains the name as written, the resolved
key and the scope for descendants. A stop must match the original spelling
even when two prefixes name the same URI. Popping restores the outer scope.
This layer expects lexical checks, including duplicate attribute spelling, to
have run already. It delegates depth, document placement and EOF to its caller.

The [token laws](../../Silmaril/Formats/Xml/Sax/Token/Thms.lean) prove that
splitting a token list preserves the batch result, including errors. They also
prove that resolving just the tag and then its children agrees with
`resolveElement`, including errors. On **every** successful `resolveChildren`,
consuming the raw forest's reference tokens restores the original stack and
emits the entire resolved forest in order. `text_tokens` and `bytes_tokens`
specialize this comparison to the root of every successful `Codec` document
and identify the declaration, doctype, prolog and epilog. These laws begin
at the raw token boundary. `rawTokens` specifies the comparison trace from a
raw tree and is never needed to consume tokens incrementally.

Check scope shadowing, prefix aliases and unprefixed attributes with
`lake build --wfail +Silmaril.Formats.Xml.Sax.Token.Examples`.

## XML carriers, codecs and PERs

`Silmaril.Formats.Xml.Codec` reads `Xml.Document` from two carriers, both
through partial decoders: bytes (`Xml.parse?`, with XML's own decoding) and
already-decoded text (`String`, where an encoding declaration is recorded but
not consulted). There is no serializer. Its `Thms` prove:

* bytes factor through text: `documentBytes = comp textBytes documentText`,
  and two byte strings are PER-related exactly when their decoded texts are;
* on `Utf8Baseline` bytes (no UTF-8 byte order mark, no encoding declaration
  other than UTF-8) XML decoding is strict UTF-8, so `documentBytes` agrees with
  `Parser.Encoding.utf8Pull documentText`; a leading UTF-8 byte order mark is
  dropped under the same declaration condition;
* fragments (element content, parsed inside a fixed wrapper element with only
  `xml` in scope) carry no declaration, so their UTF-8 bytes and their text
  agree with no side condition;
* each generated PER of `Silmaril.Formats.Parser.Per` is the corresponding
  decoder PER of `Silmaril.Formats.PER`. Invalid inputs are outside every
  domain. The syntax PERs (same AST) are included in the normalized PERs, which
  compare Clark-notation names, sorted attributes and merged text and ignore
  comments and processing instructions; both have the same domain;
* UTF-8 encoding and XML decoding are `PerObj` morphisms, inverse on baseline
  text;
* the UTF-16 byte order mark pull of the text relation accepts the UTF-16BE
  spelling of every text document, which `documentBytes` rejects.

`Silmaril.Formats.Xml.Codec.Transport` puts these readings on the shared
decode-only layer `Silmaril.Formats.Transport`: `textDecoder`, `documentDecoder`
and their composite `bytesDecoder` (which is `Xml.parse?`) are
`Transport.Decoder`s, the byte PERs are `Decoder.pullPER`s of the text PERs, and
on the UTF-8 baseline XML decoding is the decoder of `Transport.utf8List`. The
text formats reindex along `Decoder.pullFormat` to the byte relation, with
`Transport.pullComparison` an isomorphism there. No XML encoder is supplied.

`Silmaril.Formats.Xml.Codec.Carrier` exposes the formats whose carrier is the
XML AST itself: `DocumentFormat := EncCat Xml.Document` (identity, normalized,
XHTML and SVG are objects) with the pullback functors `toText` and `toBytes`
(`toBytes ≅ toText ⋙ textDecoder.pullFormat`). Reading a format from bytes is the
`Xhtml.sourceThen` composition with `Xml.parse?`; for functional formats the
generated PER is the direct pullback, and the identity and normalized formats
give the syntax and normalized byte PERs.

`Codec.Examples` checks ISO-8859-1 and US-ASCII outside the baseline,
document-versus-fragment inputs and syntax-versus-normalized pairs in the kernel.

## XML: what is implemented

| XML 1.0 / Namespaces | Status |
| --- | --- |
| §2.2 characters `[2]`, §2.3 names `[4]`–`[5]` | Checked on every character of content, attribute values, comments, PIs and CDATA |
| §2.4 character data, `]]>` excluded | Yes |
| §2.5 comments (no `--`, no trailing `-`) | Yes, kept as nodes |
| §2.6 processing instructions, target `xml` reserved | Yes, kept as nodes |
| §2.7 CDATA sections | Yes, kept as `cdata` nodes |
| §2.8 XML declaration `[23]`–`[26]`, `[32]`, `[80]`–`[81]` | Yes |
| §2.8 document type declaration `[28]` with external identifier `[75]` | Recorded only, with `[11]`/`[12]` literals checked against `[2]` Char and `[13]` PubidChar. The external subset is never read |
| §2.11 end-of-line handling | Yes |
| §3.1 start/end/empty-element tags, WFC Element Type Match, Unique Att Spec, No `<` in Attribute Values | Yes |
| §3.3.3 attribute-value normalization | As CDATA (no DTD declares other types) |
| §4.1 character references, WFC Legal Character | Yes (any number of leading zeros) |
| §4.1 entity references | The five predefined entities (§4.6) only |
| §4.3.3 encodings | UTF-8 (strict), ISO-8859-1, US-ASCII; see below |
| Namespaces §3–§6: QNames, declarations, scoping, default namespace, `xml`/`xmlns` reservations, prefix declared, unique expanded attribute names, no colons in PI targets | Yes |

## XML: the boundary

* **Internal DTD subset.** `<!DOCTYPE a [ … ]>` is rejected with
  `unsupportedInternalSubset`. Because of that, no entity can be declared, so
  every entity reference other than the predefined five is rejected with
  `undeclaredEntity`. This includes documents that rely on entities from an
  external DTD, such as `&nbsp;` from XHTML. No entity is ever expanded, so
  entity-expansion attacks cannot occur.
* **No external retrieval.** External identifiers are recorded as strings.
* **Encodings.** UTF-16 is rejected, whether it is signalled by a byte order
  mark or by a declaration, and so is every encoding name other than those in
  `Xml.encodingOf?`. XML 1.0 §4.3.3 requires conforming processors to read
  UTF-16, so the decoder is a deliberate subset. A UTF-8 byte order mark
  together with a non-UTF-8 declaration is rejected.
* **Validity** (VCs, attribute defaults, `ID`/`IDREF`, notations) is not
  checked. `version="1.x"` is parsed with XML 1.0 rules, as §2.8 directs a 1.0
  processor to do. XML 1.1 character classes and line ends are not implemented.
* **Prolog whitespace** is not kept. Adjacent text and references form one
  `text` node.
* **Bounds.** Element depth is limited by `Limits.maxDepth` (default 256).
  Loops are bounded by fuel derived from the input length. The bound is argued
  in the module documentation and exercised by tests, but not proved. Fuel is
  taken from the input length computed once, so parsing stays linear in the
  number of tags rather than recomputing remaining lengths.
* **Error offsets** count code points. A namespace error reports the start of
  its element, and a UTF-8 decoding error reports offset 0.

## SVG: what is implemented

* The root element must be `svg` in the SVG namespace
  (`http://www.w3.org/2000/svg`). Any other root gives `notSvgRoot`. Prefixed
  SVG elements are accepted.
* An element in the SVG namespace becomes `Svg.Element` with its local name.
  `isKnown` tells whether the name is in the SVG 2 element index. Unknown names
  are kept, not rejected.
* An element in any other namespace, or in none, is kept as a `foreign` XML
  subtree. Examples are XHTML in `foreignObject` and RDF in `metadata`.
* Attributes are classified as `plain` (no namespace), `xlink`, `xml`, or
  `foreign ns`. Values stay strings.
* Text and CDATA become `text`, one node per XML text or CDATA node. Adjacent
  nodes are not merged, so `a<![CDATA[b]]>` gives two nodes. Comments and
  processing instructions are dropped.
* A foreign subtree stays XML throughout, including SVG-namespace elements
  nested inside it (for example SVG inside XHTML inside `foreignObject`).

Not implemented: attribute microsyntaxes (path data, transforms, lengths,
colours, `viewBox`), CSS in `style` elements and attributes, content models and
other SVG validity rules, `xml:base`/IRI resolution, conditional processing,
scripting, animation, the DOM and rendering.

## Checks

```sh
lake build --wfail +Silmaril.Formats.Xml.Thms +Silmaril.Formats.Xml.Tests \
  +Silmaril.Formats.Svg.Thms +Silmaril.Formats.Svg.Tests
```

The tests cover each production above, with accepted and rejected documents.
They include namespace scoping and every namespace constraint, references and
illegal characters, malformed comments, PIs and declarations, the internal
subset and undeclared entities, each supported encoding and rejected encodings,
ill-formed UTF-8, the depth limit at its boundary, and long flat documents. On
the SVG side they cover attribute classification, foreign subtrees, prefixed SVG
elements, known and unknown elements, the recorded doctype, and every rejection
path.
