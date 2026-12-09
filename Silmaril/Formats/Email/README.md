# Reading a complete .eml

Import `Silmaril.Formats.Email` and open `Silmaril.Formats.Email`. Given a
`ByteArray b`, the main proposition is `Eml.Reads profile b.data.toList value`.
The value contains the ordered IMF reading and, on the MIME path, normalized
MIME fields and a recursive content tree. `Eml.exact_octets` recovers the input
from the IMF reading, including header case, folding, pre-colon whitespace,
the separator and the original encoded body. `none` and `some []` distinguish
an absent body from a present empty one. [Public import](../Email.lean) · [Relation](Eml/Defs.lean) · [Laws](Eml/Thms.lean)

```lean
import Silmaril.Formats.Email

open Silmaril.Formats.Email

#check Eml.Reads           -- full scoped relation
#check Eml.Plain.parse?    -- ByteArray → Option IMF.Message.Reading
#check Eml.hook.mail?      -- ByteArray → Option Dasl.Mail
#check Eml.strict_reads_receive
#check Eml.parse_sound
#check Eml.hook_sound
```

For checked byte windows, zero-based field occurrences and the component ownership map, see the [IMF source interface](IMF/Wire/Source/README.md).

## Choose a profile

`{}` selects ASCII headers, modern field productions, RFC 5322 originators
and a seven-bit MIME carrier. Set `production := .receive` for obsolete
productions or `edition := .rfc6854` for the updated group-capable originator
fields. Set `alphabet := .utf8` for direct internationalized headers and
IMF text. The default MIME carrier in that case is eight-bit. A caller can
explicitly select a seven-bit, eight-bit or binary outer MIME carrier. These
settings describe a stored representation. Transmission requires its own
negotiation and authorization. [Profiles](Eml/Defs.lean)

Choose `transfer := .receive` to use RFC 2045 transfer receipt throughout a
MIME tree. For example, `Eml.Reads { transfer := .receive } bytes value`
keeps modern ASCII IMF syntax and the seven-bit outer carrier. The default
`.strict` checks the existing strict transfer spelling. Every strict reading
is also a receive reading of the same bytes with the same typed result.
[Laws](Eml/Thms.lean) · [RFC 2045 §§6.7–6.8](https://www.rfc-editor.org/rfc/rfc2045#section-6.7)

| Standard sections | Whole-file contract and limits |
| --- | --- |
| RFC 5322 §§2.1–2.3, 3.5 | `Wire.frame?` checks the original physical lines. Modern IMF text forbids NUL and bare CR/LF. The hard limit is 998 octets before CRLF. A final partial body line is permitted. On the MIME path the selected carrier checks the complete file and each entity's transfer encoding checks its own body. Binary MIME data can exceed text line limits only when its enclosing domains permit it. |
| §§3.2–3.4, 4.1–4.4 | The wire lexicon supplies whole FWS, CFWS, word, scalar, address and identifier leaves. The field-value witnesses retain punctuation, comments and ordered list/group structure. Receipt admits §4 syntax and obsolete body octets. Date interpretation checks ranges, weekday agreement, numeric offsets and the UTC minute of a leap label. Historical leap-second occurrence needs a separate table. |
| §§3.6.1–3.6.8, 4.5 and RFC 6854 §§2–3 | The shared dispatcher checks all modeled fields on their entire raw bodies. Modern top-level layouts enforce Date, From, multiplicities, Sender and trace/resent blocks. The obsolete layout preserves order and repetitions, including ambiguous interpretations. Embedded MIME messages use the §5.2.1 minimum field set. Edition selection controls updated originator groups. |
| RFC 6532 §§3.1–3.3 | The concrete wire character relation implements the six UTF-8 lexical additions. Whole scalar witnesses extend unstructured VCHAR and obs-utext as well as the existing address and structured leaves. Field names remain ASCII. Unicode normalization and application address identity are caller policies. |
| RFC 6532 §§3.4–3.6 | Physical UTF-8 header lines have a 998-**octet** ceiling. The 78-character recommendation uses Unicode scalars. Opaque body bytes have no Unicode character count. Direct UTF-8 and RFC 2047 display are independent. The API does not rewrite decoded text into a header. |
| RFC 2045 §§3–5, 7–9 | The MIME adapter derives ordered name/value pairs from exactly the IMF fields, unfolds CRLF, parses the structured MIME fields, and checks Content-ID against the same msg-id production. Explicit MIME-Version or Content-* claims select the MIME path. Top-level MIME requires version 1.0. A versionless message with MIME fields can therefore be outside this profile. |
| RFC 2045 §§6.1–6.8 | Each entity consumes its own CTE. Strict transfer checks clean base64 lines of up to 76 symbols or QP text-generation spelling. Receive transfer ignores non-table base64 octets before checking quanta and padding, and removes QP transport padding at soft breaks, hard breaks and end of body. Both modes check the enclosing carrier, each identity CTE's domain and composite-type label restrictions. Unknown mechanisms with an opaque disposition yield encoded octets only. |
| RFC 2046 §§4–5.1 | Each leaf retains the transfer-decoded octets and the selected media disposition. Canonical text validation is opt-in. Multipart parsing retains order and checks the exact boundary partition, including the CRLF owned by the delimiter. Each part has independently validated IMF fields and transfer decoding. Digest parts default to message/rfc822. Preamble and epilogue are observable in the split witness and discarded by the content projection. |
| RFC 2046 §5.2 and RFC 6532 §§3.5, 3.7 | message/rfc822 accepts identity CTEs and checks the embedded ASCII message. message/global accepts transforming CTEs, then checks the decoded message with the UTF-8 grammar. A global witness requires direct UTF-8 in a message field or a descendant multipart field. A high body octet, a display string, and a separately encapsulated global message do not supply this evidence. The embedded body has its own CTE. Parameterized global is outside the registered profile. Partial and external-body retain their component observations. |
| RFC 2047 §§2–7 | Subject, Comments, Content-Description and X- fields use unstructured recognition. Address and keyword phrases and obsolete phrase runs between reply IDs use concrete word syntax. Section 6.2 elides the complete FWS between adjacent recognized words, including folds. Comments recurse through actual parentheses, retain quoted-pairs and recognize maximal ctext runs. Ordinary text and literal syntax retain their intervening whitespace after unfolding. The 75-octet word limit and context-specific B/Q rules come from EncodedWord. The 76-column sender check is available separately as `fitsWordField`. |
| Schema, DASL and CAS | The plain parser and projection instantiate `Integration.ImfHook`. A structured pair is faithful when its raw CID resolves and projection of those bytes gives the stored view under its body policy. Parsed-only objects have no exact-source lookup. The reader verifies object and raw blocks independently. Header roles come from this copy. Envelope roles join its placement to a separately supplied submission. |

[IMF message ledger](IMF/Message/README.md) · [Wire and verified errata](IMF/Wire/README.md) · [Field values](IMF/FieldValues/README.md) · [Internationalized headers](IMF/I18n/README.md) · [Encoded-words](Mime/EncodedWord/README.md) · [Mailbox integration](Integration/README.md)

## Executable subset

`Eml.Plain.parse?` accepts modern ASCII plain messages with exactly one Date
and From, in either order. Allowed additional fields are Sender, Reply-To, To,
Cc, empty Bcc and Subject. Field names are case-insensitive. Each address field
holds one dot-atom addr-spec with optional leading WSP. The date starts with
one space, an optional weekday and comma, day, month, four or more year digits,
hh:mm:ss and numeric zone, using one space between components. Subject accepts
unfolded printable ASCII and horizontal whitespace. The body uses the ordinary
IMF framing and may be absent. Unrecognized fields, duplicates, bad dates,
folds outside the subset and explicit MIME claims fail the parser.
[Parser and certificates](Eml/Plain.lean)

`Eml.project?` reads the typed date and ordered addresses, converts an ordinary
second with its offset to checked signed 64-bit POSIX time, and applies the
Subject display rule. It preserves Subject's literal outer whitespace. Bcc
distinguishes absence and a present empty list. Absent bodies project to empty
text. `hook.mail?` sequences parsing and projection, so an unprojectable
timestamp produces no semantic query result. LF normalization happens later,
under the stored DASL policy. [Projection](Eml/Projection.lean) · [Object grammar and CIDs](Dasl/README.md)

## Proof and example matrix

| Observation | Checked evidence |
| --- | --- |
| Deterministic success, byte fidelity and mailbox interpretation | `parse_sound`, `exact_octets`, `hook_sound`. [Laws](Eml/Thms.lean) |
| A real mailbox with hash-verified raw/parsed placements | `original_parses`, `verified_raw`, `faithful_pair`, `rows_agree`, `mailbox_roles`. The distinct Sender, ambiguous To and expanded envelope recipient join the same inbox as the original integration fixture. [Examples](Eml/Examples.lean) |
| Loss of syntax and line endings | `parsed_collision` has two different sources with one actual parser projection. `source_and_body` checks exact raw recovery, CRLF-to-LF normalization and the missing parsed-only source observation. [Examples](Eml/Examples.lean) |
| Variable input, negative cases and display | `independent_plain` changes date, zone, From, Subject, Bcc and body. An encoded-word lookalike survives in the local-part. `failures` covers a bad date, duplicate From and unsupported MIME. `display_and_address` derives a decoded phrase and a comment from the same structured From. [Plain examples](Eml/Examples.lean) · [Structured display](Eml/DisplayExamples.lean) |
| Modern, obsolete and UTF-8 grammar | `obsolete_only` reads an obsolete routed From with pre-colon WSP and proves modern rejection. `direct_utf8` reads a UTF-8 mailbox, Subject and body. `direct_rejects_ascii` ranges over both ASCII profiles. [Examples](Eml/Examples.lean) |
| Nested transfers and content trees | `whole_mime` checks an entire ASCII .eml containing a multipart/digest with an embedded article, plus a base64 message/global with a literal snowman in its Subject. `international_part` checks a direct UTF-8 Content-Description in a part. `binary_mime` reads 00 FF in a typed binary entity, and `binary_rejects_seven_bit` excludes that wire on the seven-bit carrier. `boundaries` rejects base64 on rfc822 and dirty strict base64 and distinguishes the seven/eight-bit domains. [MIME example](Eml/MimeExamples.lean) · [Boundary cases](Eml/Examples.lean) |
| Transfer profiles and recursive checks | `strict_reads_receive` preserves source and meaning. `padded_reads` reads a transport-padded QP message/global and `padded_rejects_strict` excludes every strict reading. `nested_padding` places that operation inside a seven-bit message/rfc822. `malformed_rejected` excludes every interpretation in either mode when the decoded inner field lacks a colon. `carrier_required` and `receive_boundaries` check carrier, identity, composite and base64 restrictions. [Laws](Eml/Thms.lean) · [Examples](Eml/TransferExamples.lean) |
| Structured RFC 2047 display | `folded_display` reads a complete From whose two folded words display as “Keith Moore” and whose nested comment contains the RFC “ab” example. The quoted-string lookalike, escaped equals and addr-spec survive. `protected_fragments` checks adjacent atom/ctext fragments and escaped space. `protected_headers` rules out display placement in the supplied Received and MIME parameter fields for any proposed reading. [Examples](Eml/DisplayExamples.lean) · [RFC 2047 §§5–8](https://www.rfc-editor.org/rfc/rfc2047#section-5) |

## Remaining scope

The general relation needs typed derivations. There is no general-purpose
wire decoder, recursive MIME-to-text flattening, or parser completeness claim.
For a text leaf, import `Silmaril.Formats.Email.Mime.Entity` and open
`Silmaril.Formats.Email.Mime.Entity`. Call
`CanonicalText.check {} (effectiveType ctx h) payload` on the decoded octets,
or `CanonicalText.decodeLeaf? {} r ctx h wire` on the transfer-encoded body.
The default checks CRLF line breaks and the US-ASCII repertoire for text/plain.
Other charset or subtype rules require a `CanonicalText.Profile`.
`CanonicalText.check_iff` and `CanonicalText.decodeLeaf?_iff` give a `CanonicalText.Represents` witness
for the same payload. [Canonical text definitions](Mime/Entity/CanonicalText/Defs.lean) · [Proofs](Mime/Entity/CanonicalText/Thms.lean)

Actual charset rendering, media validation,
fragment reassembly and fetching external bodies require additional handlers.
The explicit media, CTE, charset and field profiles cover a finite set of
registrations. An unrecognized extension can be retained without verifying
its registered semantics. MIME frame headers must also satisfy a seven- or eight-bit MIME line domain. An obsolete IMF header containing bare CR, bare LF or NUL can consequently have an IMF reading and fail the MIME adapter. MIME structured-value lexing is ASCII, including
inside comments. Internationalized structured MIME comments, parameter
extensions and RFC 6533 report formats need further work.

Transfer receipt describes how to interpret arrived bytes. Sender conformance
requires additional generation checks. The default strict QP profile selects
text generation, while binary QP generation and optional damaged-QP recovery
are separate Transfer APIs. The deterministic whole-file parser continues to
cover the plain subset above.

`Display.At` ties display to an occurrence in the supplied message's header
layout. `Display.nameDisplay` renders one complete typed display name.
Its comment observations cover phrase and address trivia and explicit
CFWS claims on typed dates, IDs, reply lists, paths, keywords and blind lists.
Quoted strings, addr-specs, ID contents, Received and MIME parameter values
have no encoded-word traversal. Comments hidden inside other lexical leaves
or consumed by structured MIME field lexing need additional placement evidence.
Discovery of unknown field syntax requires a field registry. Rendering a
recognized word uses the separate charset handler. It decodes US-ASCII, UTF-8
and ISO-8859-1. For the other listed ISO-8859 labels it renders ASCII octets
and uses U+FFFD for unmapped high octets. Other unsupported labels display in
source form. [Encoded-word charset and display rules](Mime/EncodedWord/README.md)

Global Message-ID uniqueness, historical leap seconds,
transport authorization, authentication, SMTP/IMAP/POP protocols and mailbox
access control are outside the byte interpretation. [Display](Eml/Display.lean) · [Transfer](Mime/Transfer/Defs.lean) · [CAS roles](CAS/README.md)

## Parser profiles and projections

The public email import includes a retention lattice, a separate syntax
acceptance order, and a typed parser category with DASL wire decoders and an EML
adapter. See the [API and usage guide](Category/README.md).

## Reproduce from a clean checkout

Use the repository's pinned `lean-toolchain` and `lake-manifest.json`. From
the root of a checkout containing this change, run the aggregate target.
It selects the repository source gates, all email component audits, the public
entry point, the whole-stack examples and the transitive axiom check.
The target is also in the default CI check set. [Aggregate audit](Eml/Audits.lean) · [Build](../../../Makefile)

```sh
make check CHECK_TARGETS=+Silmaril.Formats.Email.Eml.Audits
```
