# XHTML and portable markup

`Silmaril.Formats.Xhtml` treats XHTML as a relation over the existing
namespace-well-formed XML document AST. XML well-formedness and decoding are
provided by `Silmaril.Formats.Xml`. XHTML adds a conservative XHTML 1.0
namespace, root, and vocabulary profile. The profile does not claim HTML
tree-builder or browser-repair behavior.

`sourceThen` composes any XML-source relation with an XML-based format relation.
The current byte instance is `bytesRelation`. UTF-16 and binary XML sources can
use the same relation when their adapters are added.

Portable XML/HTML/browser comparison belongs to the separate `Markup` leaf. This
Formats contribution exposes the XML carrier and composition seam that leaf can
consume without introducing a `Formats` to `Parse` dependency.

The XHTML profile follows XHTML 1.0 Second Edition, §4, and the XML 1.0 Fifth
Edition plus Namespaces in XML 1.0 Third Edition already pinned in
[`xml-svg.md`](xml-svg.md). The WHATWG HTML syntax and browser-repair profile
remain separate consumer profiles and are connected at the Parse boundary.

## Normative sources

* `w3c-xhtml-10-2e-20180327` in [`references.bib`](../../../references.bib),
  §4, retrieved 2026-12-08. The retrieved HTML SHA-256 is
  `42468bf357babdcbb440538bff0ebf05386e25eed7bc56cd6f2976df88450c6d`.
* [WHATWG HTML syntax](https://html.spec.whatwg.org/multipage/syntax.html),
  §§13.1.2.1–2, retrieved 2026-12-08. This source describes text/html parsing
  and does not define the XML AST constraints used here.

The current Lean profile covers XML namespace, root, vocabulary, and XML-attribute
constraints. XHTML content models, DTD validity, CSS, scripting, and browser
tree construction are outside this module. `hasXhtmlDoctype` exposes the XHTML
1.0 document-type condition separately so callers can choose the conformance
level they require.
