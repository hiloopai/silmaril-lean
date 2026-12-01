# Concrete Internet Message Format wire grammar

Import `Silmaril.Formats.Email.IMF.Wire.Thms`. Pass `Wire.grammar` to
`Message.Reads` or `Message.Accepts` for RFC 5322 on original ASCII octets.
Select `.modern` for generation and `.receive` for the combined current and
obsolete language. Choose the originator edition independently with `.rfc5322`
or `.rfc6854`. A `Message.Reading` retains the field witnesses. Its
`Interpretable` predicate additionally requires their interpretations to succeed,
including the calendar and zone checks for Date. [API](Thms.lean) · [Message contract](../Message/README.md)

## Entry points

| Call | Contract |
| --- | --- |
| `frame? encoding profile bytes` | Executable physical and section checks returning a `Message.Frame`. `frame_iff` characterizes success in both directions. `scan_wire` proves byte-for-byte reassembly from the scanner itself. All message readings of the same bytes share one frame, even across profiles and editions (`frame_unique`). |
| `(lexicon enc).reads p term source value` | One entire lexical production with significant octets. `lexicon_reads_iff` gives a finite concrete witness in either direction for all nine FieldValues terminals. |
| `address enc p source result` | One entire mailbox, mailbox-list, address or address-list, as selected by the result constructor. `address_receive` preserves that result. `reads_receive` preserves the entire message reading on the same bytes. `address_language_strict` and `message_language_strict` prove proper inclusion after existentially quantifying all readings. |
| `readSimpleAddress? bytes` and `SimpleAddress.generate?` | Executable ASCII dot-atom addr-spec subset. Supply dotted local and domain labels to generate, or supply original octets to recognize. Success embeds the exact input as the significant mailbox in a singleton list. |
| `generateMessage? date author body` | Returns a reading with canonical Date and From field names, the rendered modern date, the checked address and the optional exact body. Uses nonempty WSP for date whitespace leaves. `generate_sound` proves both `Reads` and `Interpretable` for the output on `reading.frame.wire`. |

For example, `readSimpleAddress?` accepts `a.b@example.org`. The full
relation also accepts a quoted local-part containing a folded space and a
literal domain. It gives the same ordered group members when that address
is carried from sending to receiving. [Checked examples](Examples.lean)

## Standards coverage ledger

| RFC 5322 | Concrete productions and checks |
| --- | --- |
| §§2.1–2.3, 3.5, 4.1 | Split only CRLF. Headers require a terminating CRLF. The first empty physical line starts the body, whose last line may be partial. EOF after the headers gives `none`. A separator at EOF gives `some []`. A WSP-leading line continues the preceding field. Its CRLF and WSP remain in the field body. Each name must be nonempty ASCII ftext. Preserve its case, the first colon, and any receive-only pre-colon WSP. |
| §§2.1.1, 2.2, 3.2.2, 3.5, 4.1–2 | Enforce 998 octets on each physical line before unfolding, including the name and colon. Modern headers and complete address spans enforce the header alphabet and exclude all-WSP continuation lines, including adjacent folds in different words. A modern body line permits text (§3.5). The `obsBody_iff` theorem derives the receive alphabet from the published obs-body production. It permits each ASCII octet individually through its outer repetition, including NUL, bare CR and bare LF. CRLF still delimits lines. Header controls require a licensing field production as well as a frame. The 78-character limit is a recommendation. |
| §§3.2.1–2, 4.1–2 | `quotedPair`, obs-qp, obs-NO-WS-CTL, ctext/obs-ctext, ccontent, arbitrarily nested comment, FWS/obs-FWS and CFWS. Each fold ends in nonempty WSP. Modern FWS has at most one fold. Corrected obs-FWS is `1*([CRLF] WSP)`, including consecutive folds with no initial WSP. |
| §§3.2.3–5, 4.1 | specials, atext, atom, dot-atom-text, dot-atom, qtext/obs-qtext, qcontent, quoted-string, word, phrase and obs-phrase. The display-name's concrete word and CFWS leaves render through the existing FieldValues phrase surface. FieldValues supplies unstructured/obs-unstruct, obs-utext and obs-phrase-list. |
| §§3.4, 3.4.1 | addr-spec, local-part (dot-atom or quoted-string), domain (dot-atom or domain-literal), dtext, name-addr, angle-addr, display-name, mailbox, address, group, group-list, mailbox-list and address-list. Group-list admits members, CFWS or omission at the group site. |
| §4.4 | obs-local-part uses dotted words, obs-domain uses dotted atoms, obs-dtext adds controls and quoted-pair. obs-angle-addr contains obs-route with a required first @domain and colon. obs-domain-list supports leading CFWS/commas, intermediate CFWS and omitted later hops. obs-mbox-list and obs-addr-list require a real element. obs-group-list permits a comma-only list with optional CFWS at each slot. |
| §§3.3, 3.6, 4.3, 4.5 | The existing productions consume the concrete leaves on whole field bodies. Message owns dispatch, ordering, cardinality, obsolete outer fields and edition-specific originators. These remain available through the single grammar instance. |
| RFC 6532 §§3.1–3.4 | The UTF-8 framing and lexical/address entry points use whole RFC 3629 scalars. `character_utf8` identifies the executable classifier with `I18n.apply6532 asciiAlphabet` for every rule, including unchanged ASCII ftext. The line limit counts octets. |

[Framing](Framing.lean) · [Octet classes](Octets.lean) · [Lexical productions](Lexical.lean) · [Addresses](Address.lean) · [Field values and errata](../FieldValues/README.md) · [RFC 6532 profile](../I18n/README.md)

## Source and interpretation

A lexical witness evaluates to a `Piece` carrying its source, significant
octets, validity checks and use of obsolete syntax. A lexical or address reading requires a finite witness
of the corresponding production, evaluated on the entire source. For a quoted string or literal, unfolding removes the CRLF and
preserves the adjacent WSP. Quoted-pair drops its backslash. Optional outer
CFWS and quote delimiters disappear from the value. Domain-literal brackets
remain. FWS and CFWS return empty content at the FieldValues boundary.
[Lexical adapter](Lexical.lean)

A mailbox observation is significant local-part, `@`, and significant domain.
Keep the witness or source for component boundaries, display-name, quoting,
and route. Mailbox identity and retransmission require the component information
or original spelling retained there. Group names collapse inter-token CFWS
to one space and retain quoted whitespace. Address lists drop null slots and
preserve order, groups and multiplicity. [Address observations](Address.lean)

## Verification and scope

The example `legacyWire` contains a valid Date and a mixed-case From with a
pre-colon tab, obsolete route, quoted word in a dotted local-part and CFWS in
the domain. It has a receive reading and no modern reading. The strict address
witness uses an escaped NUL inside a quoted local-part. The malformed From
with only comma slots has a physical frame and no message reading in either
profile. Tests also exercise the 998/999 boundary, UTF-8, nested escaped
comments, folded quoted strings, received paths, body presence and the simple
generators. [Examples](Examples.lean) · [Strictness proofs](../../../../Proofs/Formats/Email/IMF/Wire/Strict.lean)

The full address and message languages are declarative. Framing and the
simple subset are executable. The whole-message instance uses ASCII because
the existing unstructured-field witness stores an ASCII VCHAR. End-to-end
RFC 6532 unstructured fields require extending that witness. MIME and
encoded-word interpretation, SMTP/IDNA validation, and CAS or application
integration have separate contracts. [Definitions](Defs.lean)

```sh
lake build --wfail +Silmaril.Formats.Email.IMF.Wire.Audits
make check CHECK_TARGETS='+Silmaril.Formats.Email.IMF.Wire.Thms +Silmaril.Formats.Email.IMF.Wire.Audits'
```

The audit checks transitive axioms of declarations owned by the wire modules,
proofs and examples. The RFC Editor text of RFC 5322 has SHA-256
`cb459acca15a2aa895863eaeff6f1d5b9c4ca15578ae3e3706f757787a385969`.
[RFC 5322](https://www.rfc-editor.org/rfc/rfc5322.txt) · [Verified EID 1908](https://www.rfc-editor.org/errata/eid1908) · [RFC 6532](https://www.rfc-editor.org/rfc/rfc6532#section-3.2) · [Axiom audit](Audits.lean)
