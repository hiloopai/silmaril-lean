# RFC 6532 internationalized Internet messages

Import `Silmaril.Formats.Email.IMF.I18n.Thms` for the lexical profile, line measurements and `message/global` relations. The input alphabet is `UInt8`. For example, the checked message with `From: é@例.test` and `Subject: 🙂` uses the literal octets `C3 A9`, `E4 BE 8B` and `F0 9F 99 82`. Its date, separators, spaces and CRLFs are fixed wire bytes. The fixture varies three spans in this message. [Examples](Examples.lean)

## Contract with the IMF grammar

Supply the base RFC 5322 terminal languages as `base : Lexicon`. Each language consumes one whole production span. Select `base` for ASCII or `apply6532 base` for direct UTF-8, then build the containing productions using that lexicon. The two equations below hold for every base. [Definitions](Defs.lean) · [Theorems](Thms.lean) · [RFC 6532 §§3.1–3.3](https://www.rfc-editor.org/rfc/rfc6532#section-3.1)

| Production | Language after applying RFC 6532 | Example use |
| --- | --- | --- |
| `VCHAR` | base ∪ UTF8-non-ascii | Unstructured text such as Subject, quoted-pair |
| `ctext` | base ∪ UTF8-non-ascii | Comments |
| `atext` | base ∪ UTF8-non-ascii | Atoms, local-parts, domain labels, Message-IDs |
| `qtext` | base ∪ UTF8-non-ascii | Quoted strings |
| `text` | base ∪ UTF8-non-ascii | IMF text body |
| `dtext` | base ∪ UTF8-non-ascii | Domain literals |
| `ftext` | base | ASCII field names |

`utf8NonAscii` reuses the repository's RFC 3629 multibyte language. `mem_utf8NonAscii_iff` characterizes a member as the exact encoding of one Unicode scalar at or above U+0080. `takeNonAscii?` reads at most four octets at the cursor. By `takeNonAscii?_iff`, success with `(span, rest)` is equivalent to membership of `span` and the original input being `span ++ rest`. A malformed suffix can be handled independently by the next production. [UTF-8 language](../../../Utf8/Defs.lean) · [Span laws](Thms.lean)

Use `Grammar.terminal` at each reference to a lexical rule and `Grammar.fixed` for unaffected languages such as punctuation, digits or folding whitespace. Alternation, sequence and repetition compose as `alt`, `seq` and `many`. Each carries its monotonicity proof. `Grammar.ascii_le_utf8` therefore preserves every accepted base spelling on the same bytes. A recursive address or header relation can use the same result after proving pointwise monotonicity in its terminals. The fixture checks this inclusion for its mailbox and its message. The concrete IMF adapter still owns the ASCII alternatives, obsolete syntax, token placement, folding, structured fields, message framing and field cardinality. It must use the upgraded terminals inside derived productions such as dot-atom, quoted-string, Received's for clause and Message-ID. ASCII generation for Message-ID remains an option under §3.3. [Combinators](Defs.lean) · [Inclusions](Thms.lean)

Measure each physical text line before unfolding. Remove the terminating CRLF and include the field name, colon, spaces and continuation whitespace that occur on the line. `measureLine?` requires complete UTF-8 and rejects embedded CR or LF. Its theorem relates both counts to the same bytes and scalar sequence. The hard bound is **998 octets**. The **78-character** recommendation counts Unicode scalars. For example, 78 copies of é occupy 156 octets and meet both limits. At 499 copies the line reaches exactly 998 octets. At 500 copies it exceeds the hard bound. The MIME layer owns the transfer domain of a binary payload. [Line measurements](Defs.lean) · [RFC 6532 §3.4](https://www.rfc-editor.org/rfc/rfc6532#section-3.4)

## MIME boundary

The registration for `message/global` specifies a complete internationalized message and defines no parameters. `GlobalPayload message payload` requires a derivation of the complete decoded message on those exact bytes and a direct eight-bit UTF-8 value in a message header or any descendant body-part header. The supplied relation must return validated source field values at their respective MIME layers. A UTF-8 text body with entirely ASCII headers does not qualify. An ASCII RFC 2047 spelling counts as ASCII even if it displays non-ASCII characters. [Payload contract](MessageGlobal.lean) · [RFC 6532 §3.7](https://www.rfc-editor.org/rfc/rfc6532#section-3.7)

`transferAllowed prior` admits every CTE label for `message/global` and delegates all other media types to the caller's policy. Pass `Mime.Entity.labelAllowed` for the RFC 2045/2046 baseline. Each other newly registered message subtype has its own rules. After MIME dispatch, `globalBody_iff` checks the actual decoder result against the original payload. The 7bit, 8bit and binary identity mechanisms require their respective wire domains. Base64 and quoted-printable can carry any such message on a seven-bit channel. Both construction theorems prove the encoded wire satisfies the seven-bit domain and receipt recovers the exact payload. 8bit or binary is recommended where the channel permits it. Unknown mechanisms retain the existing opaque receiver disposition. [Transfer laws](Thms.lean) · [RFC 6532 §§3.5, 3.7](https://www.rfc-editor.org/rfc/rfc6532#section-3.5)

The concrete MIME adapter must add subtype dispatch and apply transfer decoding at each encapsulation level. It must supply the validated field-value observations for the payload, with direct UTF-8 at top-level and part-header grammar sites. The existing ASCII MIME reader checks `Frame.Exact` with a seven-bit header domain and `Field.valid` on unfolded ASCII values. A global entity needs the corresponding internationalized frame checks, exact source slices and recursive body interpretation. Unrecognized `message/global` can receive the RFC 2046 application/octet-stream disposition. [Existing MIME frame](../../Mime/Entity/Defs.lean) · [Existing MIME fields](../../Mime/Entity/Headers.lean) · [RFC 2046 §5.2.4](https://www.rfc-editor.org/rfc/rfc2046#section-5.2.4)

## Encoded-words, addresses and reports

- Direct UTF-8 is available at all six extended sites. RFC 2047 encoded-words have their own ASCII envelope, permitted positions, charset and display rules. RFC 6532 discourages generating them. Converting one to direct UTF-8 requires revalidating the resulting field syntax. The profile retains both composed and decomposed spellings. RFC 6532 recommends NFC and discourages NFKC. Address equality, normalization and IDNA conversion require separate policies. [Encoded-word contract](../../Mime/EncodedWord/README.md) · [RFC 6532 §§3.1, 3.6](https://www.rfc-editor.org/rfc/rfc6532#section-3.6)
- RFC 6531 defines the SMTP envelope Mailbox extensions, including U-labels and UTF-8 in local-parts. Its data-level trace rules affect Return-Path and Received, including internationalized domains and the WITH values UTF8SMTP, UTF8SMTPA, UTF8SMTPS and UTF8SMTPSA. Transport over SMTP requires authorization via SMTPUTF8. Applying this header profile performs no DNS or IDNA checks, EHLO negotiation, MAIL/RCPT exchange or relay decision. [RFC 6531 §§3.2–3.4, 3.7.3, 4.3](https://www.rfc-editor.org/rfc/rfc6531#section-3.7.3)
- RFC 6533 uses `message/global` for returned message content and `message/global-headers` for returned headers alone. `message/global-delivery-status` and `message/global-disposition-notification` carry machine-readable DSN and MDN attributes with their own CTE requirements. The UTF-8 address type applies to Original-Recipient and Final-Recipient, with native, unitext or seven-bit-safe xtext spellings depending on context. Other field semantics include Localized-Diagnostic with distinct language tags, and Disposition-Notification-To as an address field. A report adapter owns these field grammars, multipart/report structure, ORCPT conversion and report generation. [RFC 6533 §§3–6](https://www.rfc-editor.org/rfc/rfc6533#section-3)

## Verification

Run with the toolchain in `lean-toolchain`. The audit checks declarations from the profile, proofs and examples, including transitive dependencies.

```sh
lake build --wfail +Silmaril.Formats.Email.IMF.I18n.Audits
make check CHECK_TARGETS='+Silmaril.Formats.Email.IMF.I18n.Thms +Silmaril.Formats.Email.IMF.I18n.Audits'
```

RFC Editor text editions and SHA-256 digests:

- A. Yang, S. Steele and N. Freed, *Internationalized Email Headers*, RFC 6532 (2012), §§3.1–3.7. `154317842bdd99e2030117a808d2d74039932d1c1c3d4b014cc865069066c6cb`. The published §3.2 lists six extensions. Reported EID 6036 proposes a separate change to RFC 2045 token syntax. [RFC text](https://www.rfc-editor.org/rfc/rfc6532.txt) · [Erratum](https://www.rfc-editor.org/errata/eid6036)
- F. Yergeau, *UTF-8, a transformation format of ISO 10646*, RFC 3629 (2003), §4. `a2a3a39457d30420c812f87a38cc2b9194832f6982ef17e619de7d816879d6a6`. [RFC text](https://www.rfc-editor.org/rfc/rfc3629.txt)
- P. Resnick, *Internet Message Format*, RFC 5322 (2008), §§2.1.1, 3–4. `cb459acca15a2aa895863eaeff6f1d5b9c4ca15578ae3e3706f757787a385969`. [RFC text](https://www.rfc-editor.org/rfc/rfc5322.txt)
- J. Yao and W. Mao, *SMTP Extension for Internationalized Email*, RFC 6531 (2012), §§3–4. `4f48303f7b7659d0b3149730b51a03d59799a95b4d2ca7d913533f97b9db4b40`. [RFC text](https://www.rfc-editor.org/rfc/rfc6531.txt)
- T. Hansen et al., *Internationalized Delivery Status and Disposition Notifications*, RFC 6533 (2012), §§3–6. `9b852463bef94f202e9b53205212263c7fa5a932f40ee514f29f0c4ed27f7659`. [RFC text](https://www.rfc-editor.org/rfc/rfc6533.txt)
