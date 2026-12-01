# RFC 5322 field values

Import `Silmaril.Formats.Email.IMF.FieldValues.Thms`. A field witness retains
the exact source octets, including casing, leading zeros, folds and comments.
`g.Syntax L profile body` checks the ABNF shape and the lexical leaves.
`g.Reads L profile body value` additionally interprets the witness. Both
relations consume the entire body. Every modern witness gives a receive
witness on the same octets with the same interpretation. [Definitions](Defs.lean) · [Laws](Thms.lean)

## Field dispatch

| Field body | Production | Modern syntax | Additional receive syntax |
| --- | --- | --- | --- |
| Date, Resent-Date | `dateTime` | Optional weekday and comma, day/month/year, clock with optional seconds, signed four-digit zone, optional trailing CFWS | All §4.3 component alternatives can mix with modern components. Two- and three-digit years, optional CFWS on individual components, named and military zones |
| Message-ID, Resent-Message-ID | `messageId` | Optional outer CFWS, angle brackets, bare dot-atom-text on the left, dot-atom-text or no-fold-literal on the right | §4.5.4 local-part and domain alternatives, including their lexical CFWS. Each no-fold-literal contains zero or more profile-specific dtext leaves |
| In-Reply-To, References | `references` | One or more adjacent msg-id productions, each with its own optional CFWS | Zero or more phrases or IDs in any order. Interpretation discards phrases and preserves identifier order and multiplicity |
| Return-Path | `returnPath` | An angle-addr, or a null path with independent optional CFWS before, inside and after its brackets | The same path with receive lexical/address leaves |
| Received | `received` | Optional nonempty token list or CFWS, semicolon, date-time. Each token is a word, angle-addr, addr-spec or domain | The stamped form can use receive leaves and date components. The §4.5.7 form ends after its token list or CFWS and permits an empty body |
| Keywords | `keywords` | One or more comma-separated phrases. A modern phrase is one or more words | §4.1 obs-phrase starts with a word and can continue with words, periods or CFWS. In obs-phrase-list, each comma-delimited slot can hold a phrase, CFWS or nothing |
| Subject, Comments, optional-field bodies | `unstructured` | Zero or more optionally FWS-prefixed VCHARs followed by zero or more WSP octets | Corrected obs-unstruct (§4.1), including NUL, DEL, bare LF, bare CR and obsolete folds. The interpreted value equals the original octets |

These body rules also serve the corresponding §4.5.1, §§4.5.4–4.5.8 field
productions. For Received, `received_stamped_iff` exposes the exact token
prefix, separator and independently interpreted date slice.
`received_unstamped_iff` characterizes the §4.5.7 branch in both directions.
The outer grammar must pair a stamped value with the §3.6.7 field-name
production and an unstamped value with §4.5.7. EID 5867's proposed change to
the latter is held for document update. [RFC 5322 §3.6](https://www.rfc-editor.org/rfc/rfc5322#section-3.6) · [§4.5](https://www.rfc-editor.org/rfc/rfc5322#section-4.5) · [EID 5867](https://www.rfc-editor.org/errata/eid5867)

## Adapter for a complete grammar

`Wire.lexicon .ascii` implements the terminals below on RFC 5322
octets. `Wire.lexicon_reads_iff` exposes a concrete witness for each such
reading. [Wire adapter](../Wire/README.md)

Supply two whole-span relations of type
`Terminal → List UInt8 → List UInt8 → Prop` in `Lexicon`. Their arguments
are the terminal, its exact source and its interpreted content. Set `modern`
to the §3 relation and `extra` to the additional §4 readings. The full
receiver relation can be used for `extra` when it includes every modern
reading. A parser that consumes a whole slice can supply the graph
`fun k src value => parse k src = some value`. Ambiguous lexical grammars
can supply relations directly. Coverage of the composed grammar assumes these
relations recognize exactly the specified leaves with the meanings below. [Contract](Contract.lean)

| Terminal | Adapter obligation |
| --- | --- |
| `vchar` | One entire visible character with identical source and value, including one UTF-8 scalar in the internationalized profile |
| `fws`, `cfws` | Recognize one entire nonempty production, returning `[]`. Optionality belongs to the enclosing field. Use corrected obs-FWS for receipt |
| `word`, `dotAtomText`, `dtext` | One complete word (atom or quoted-string), one unpadded dot-atom-text with identical content, or one dtext production. Receive dtext includes obs-dtext, which can consume a whole quoted-pair. Supply the interpreted word or dtext content |
| `localPart`, `domain` | Supply the profile's full address subproduction and its significant octets. Remove syntactically invisible CFWS, interpret quoted content and retain domain-literal brackets to agree with the no-fold-literal observation |
| `addrSpec`, `angleAddr` | Supply the complete profile-specific production and the application's address octets. Return-Path uses the angle-addr result as the non-null path. Received retains token class and content |

For a field on the original `wire`, call `g.ReadsAt L p wire start stop value`
with `start` just after the colon and `stop` just before the terminating CRLF.
This checks both bounds and selects exactly `[start, stop)`. Internal CRLF
and the space after the colon belong to the slice. The enclosing grammar
owns field-name syntax (including obsolete pre-colon WSP), line boundaries
and length limits, the §3.2.2 modern whole-field restriction on all-WSP
continuation lines, field ordering, cardinality and body framing. That
whole-line rule can depend on adjacent lexical slices. [Span adapter](Defs.lean) · [Checked slice](Examples.lean)

## Interpretation and limits

- Dates use Gregorian month lengths and the stated local date for weekday agreement. Years must resolve to at least 1900. Width matters on receipt. `49`, `50`, `049` and `0049` resolve to 2049, 1950, 1949 and 49 respectively, so the last fails semantic validation. Hours range from 00 to 23, minutes from 00 to 59 and seconds from 00 to 60. Seconds can be absent. [DateTime](DateTime.lean) · [RFC 5322 §3.3](https://www.rfc-editor.org/rfc/rfc5322#section-3.3)
- A numeric zone's last pair must be below 60 before conversion to signed minutes. The hour pair can reach 99. Negative zero retains its unknown-local-offset meaning. The ten fixed names use the RFC offsets. A–I and K–Z in either case use the §4.3 default equivalent to `-0000` without out-of-band information. Name spelling and military letters remain in the witness. Unlisted multi-letter names mentioned in prose have no obs-zone ABNF branch. [RFC 5322 §4.3](https://www.rfc-editor.org/rfc/rfc5322#section-4.3)
- The semantic date profile reuses `MailDate.DateTime.Valid`. A second of 60 must fall in the last minute of a UTC day after applying the stated displacement. Verification of an actual leap insertion requires an external time history. ABNF acceptance remains available for values that fail these checks. [Mail date semantics](../../../MailDate/Defs.lean) · [Date examples](Examples.lean)
- Identifier observations retain the two significant sides. Global uniqueness belongs to the generator. Keywords return ordered source spans for the non-null phrases. Unstructured fields return the raw body, including folds. Display normalization, RFC 2047 decoding, RFC 6532 UTF-8 and SMTP-specific Received clauses are separate layers. Syntax and readings are relations with finite witnesses. The library supplies neither a parser for the shared leaves nor a uniqueness claim for ambiguous tokenizations. [Identification](Identification.lean) · [Phrases](Phrases.lean) · [Trace](Trace.lean) · [Unstructured](Unstructured.lean)

## Editions and errata

The RFC Editor text of RFC 5322 (October 2008) has SHA-256
`cb459acca15a2aa895863eaeff6f1d5b9c4ca15578ae3e3706f757787a385969`.
The grammar incorporates verified EID 1905's corrected obs-unstruct,
EID 3979's CFWS-only Received prefix and EID 6639's optional FWS before
obs-zone. EID 1908 applies at the FWS lexical boundary. EIDs 2726 and
5905 are held for document update. The published numeric-zone rule applies.
[Text](https://www.rfc-editor.org/rfc/rfc5322.txt) · [Errata index](https://www.rfc-editor.org/errata/rfc5322) · [1905](https://www.rfc-editor.org/errata/eid1905) · [1908](https://www.rfc-editor.org/errata/eid1908) · [3979](https://www.rfc-editor.org/errata/eid3979) · [6639](https://www.rfc-editor.org/errata/eid6639)

RFC 6854 updates the From/Sender and corresponding resent address fields.
Its changes leave these field bodies intact. RFC 6532 §3.2 defines a
separate internationalized profile. The RFC Editor text hashes are
`9f3dee8d37209eabd4dea53b4458599df96fe01f4ed144b948f6bc57fcc3603c` and
`154317842bdd99e2030117a808d2d74039932d1c1c3d4b014cc865069066c6cb`,
respectively. [RFC 6854](https://www.rfc-editor.org/rfc/rfc6854.txt) · [RFC 6532](https://www.rfc-editor.org/rfc/rfc6532.txt)

## Verification

The repository pin is `leanprover/lean4:nightly-2026-11-05`.
The examples instantiate a finite table of individual lexical readings.
The audit imports the checked witnesses and implementation proofs and rejects
transitive dependencies outside the repository axiom policy. [Examples](Examples.lean) · [Audit](Audits.lean)

```sh
lake build --wfail +Silmaril.Formats.Email.IMF.FieldValues.Audits
make check CHECK_TARGETS='+Silmaril.Formats.Email.IMF.FieldValues.Thms +Silmaril.Formats.Email.IMF.FieldValues.Audits'
```
