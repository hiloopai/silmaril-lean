# The Markup region: HTML as a parser object, and XML/HTML comparison

`Markup` is a leaf integration region with deps `Formats` and `Parse`. It holds what needs both:

| Module | Contents |
| --- | --- |
| `Silmaril.Markup.Html` | `htmlRel`, `htmlParserObj`: the single `ParserObj` for the bounded HTML parser `Silmaril.Parse.Html.parse?` |
| `Silmaril.Markup.WebTiles` | `htmlResourceParser`: the HTML instance of the generic Web Tiles typed-resource API in `Formats` |
| `Silmaril.Markup.Compare` | The XML/HTML comparison below |

Neither `Formats` nor `Parse` imports the other, and no region imports `Markup`.

Migration from earlier names:

| Before | Now |
| --- | --- |
| `Silmaril.Parse.MarkupCompare.*` | `Silmaril.Markup.Compare.*` |
| `Silmaril.Parse.MarkupCompare.htmlRel` | `Silmaril.Markup.Html.htmlRel` |
| `Silmaril.Formats.WebTiles.htmlParserObj` | `Silmaril.Markup.Html.htmlParserObj` |
| `Silmaril.Formats.WebTiles.html_parser_functional` | `Silmaril.Markup.Html.htmlParserObj_functional` |
| `Silmaril.Formats.WebTiles.htmlResourceParser` | `Silmaril.Markup.WebTiles.htmlResourceParser` |

## Comparing the bounded XML and HTML parsers

`Silmaril.Markup.Compare` relates two existing parsers and changes neither:
the XML 1.0 + Namespaces parser object `Silmaril.Formats.Xml.Adapter.xmlRel`
(see [xml-svg.md](xml-svg.md)) and the bounded HTML fragment parser
`Silmaril.Markup.Html.htmlRel` (the graph of `Silmaril.Parse.Html.parse?`). It is a leaf. Nothing in the library imports it.

## What is related

Both parses are projected to the namespace-free tree `Xml.Adapter.Plain`:

* `xmlProj d = [plainOf d.root]`: names as written, namespace declarations
  dropped, CDATA read as text, comments and processing instructions dropped.
* `htmlProj h = ofHtmlList h.children`: forgets nothing.

`Corresponds x h` requires the XML document to be in the bounded common fragment
`DocumentInFragment` and requires the projections to be equal. The fragment has
no prefixes, no namespace declarations, no doctype, and no comments or
processing instructions. `Agree bytes` means both parsers accept and their
parses correspond. `agreeRel` is the meet of the two projected relations in the
fixed-AST lattice on `List Plain`, with morphisms `agreeToXml` and `agreeToHtml`.
`Diverges` lists the three ways the parsers can differ: XML only, HTML only, and
both accepting with different projections.

## Proved

* `agree_iff_agree?`: an executable check decides agreement.
* `agree_not_diverges`: agreement excludes divergence, because both relations
  are functional.
* `agreeRel_functional`, `accepts_agreeRel_of_agree`.

## Kernel-checked witnesses

| Behaviour | Bytes | Outcome |
| --- | --- | --- |
| Element, nesting | `<a b='c'>d</a>`, `<main><a href='next.html'>Next</a></main>` | agree |
| Empty element | `<p><br/><br></br></p>` | agree |
| Case is preserved | `<A X='1'>t</A>` | agree (WHATWG would lowercase) |
| Casing mismatch | `<A></a>` | both reject (bounded HTML is case-sensitive) |
| `svg` without namespace | `<svg><use href='#icon'/></svg>` | agree as plain markup; not SVG |
| Namespace declaration | `<p:a xmlns:p='urn:x'/>` | different projections |
| `xml:lang` | `<a xml:lang='en'/>` | same shape, outside the fragment, so not agreement |
| Undeclared prefix | `<p:a/>` | HTML only |
| Duplicate attribute | `<a x='1' x='2'/>` | HTML only |
| Two top-level elements, text only | `<a/><b/>`, `hello` | HTML only |
| Character reference | `<a>&amp;</a>` | different (`&` against `&amp;`) |
| Undeclared entity | `<a>&nbsp;</a>` | HTML only |
| Whitespace after the root | `<a/>\n` | different |
| XML declaration, comment, CDATA | `<?xml version='1.0'?><a/>`, `<a><!--c--></a>`, `<a><![CDATA[x]]></a>` | XML only |
| Unquoted attribute | `<img src=x/>` | both reject |

## Limits

Agreement is not proved for a syntactic class of byte strings. It is decided
per input (`agree?`) and witnessed on the inputs above. Neither parser is a
conforming HTML parser: there is no tree builder, no insertion modes, no
character references, and no foreign-content (SVG/MathML) integration in HTML.
SVG is read only as XML (`Xml.Adapter.svgRel_eq_relMap`).
