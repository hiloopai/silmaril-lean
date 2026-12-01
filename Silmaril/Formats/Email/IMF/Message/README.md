# Internet Message Format structure

Import `Silmaril.Formats.Email.IMF.Message.Thms`. `Reads G profile edition wire reading`
relates original octets to an ordered, typed reading. `Accepts` existentially
quantifies that reading. Choose `.modern` for generation or `.receive` for the
§4 extensions. Independently choose `.rfc5322` or `.rfc6854` for originator
syntax. [Definitions](Defs.lean) · [Public laws](Thms.lean)

## Standards coverage ledger

| Source | Checked here | Concrete dependency or semantic observation |
| --- | --- | --- |
| RFC 5322 §§2.1–2.3, 3.5, 4.1 | `Frame.wire` reassembles every field with its colon and terminating CRLF. `none` ends at the headers. `some body` adds a CRLF and the exact body, including an empty or unterminated final line | `Grammar.framed` supplies physical lines, the header/body boundary, folding and the profile's body grammar. The 998-character limit is a physical-line constraint. The 78-character limit and avoidance of body controls are recommendations |
| §§2.2, 3.6.8, 4.5.8 | `RawField.validName` checks nonempty printable ASCII excluding colon and space. `RawField.tag` performs ASCII case-insensitive dispatch before checking the body. Extensions require a valid unreserved name and a whole unstructured body | Original name, pre-colon bytes, leading whitespace, comments and interior folds survive in `Header.raw`. Unfolding and display are downstream observations |
| §§3.6, 3.6.6–7 | `Layout.current` comprises a sequence of blocks and an ordered regular suffix. Each trace has optional Return-Path, one or more Received, then zero or more extensions. Each resent block carries its own cardinality checks | Adjacent resent sets have witnessed boundaries. No sorting, deduplication or assumption of a unique partition. Transport must preserve trace/resent order |
| §§3.6, 3.6.1–5 | Exactly one Date and From. At most one Sender, Reply-To, To, Cc, Bcc, Message-ID, In-Reply-To, References and Subject. Comments, Keywords and extensions may repeat. A From with more than one mailbox requires Sender | `modern_required` and `modern_regular_count` count tags across the entire raw frame, including the prefix blocks |
| §3.6.6 | Exactly one Resent-Date and Resent-From per set. At most one each of Resent-Sender, Resent-To, Resent-Cc, Resent-Bcc and Resent-Message-ID. Multi-mailbox Resent-From requires Resent-Sender in the same set | The prose requires Resent-From when resending. Resent fields carry history and are excluded from the original destination projection |
| §§4, 4.5.1–8 | `Layout.obsolete` checks the literal `obs-fields` alternatives. Fields may repeat, occur in any order or be absent. An obsolete outer field permits `*WSP` before its colon. Resent-Reply-To is a reserved, receive-only address-list | Repeated destinations retain occurrence boundaries and address order in `destinationOccurrences`. Flattening gives the §4.5.3 suggested concatenation. Repetitions of other fields and out-of-block trace/resent fields retain their unspecified interpretation |
| RFC 6854 §§2.1–2.2, 3 | The updated §3 From and Resent-From also admit address-list. Sender and Resent-Sender also admit a single address. The mailbox count includes group members. A sender group has at most one mailbox. Empty groups are representable | `reads_6854` embeds the original profile on the same witness. The limited-use advice to avoid originator groups is observable with `usesOriginatorGroup` |

[RFC 5322 §§2–4](https://www.rfc-editor.org/rfc/rfc5322.html#section-2) · [RFC 6854 §§2–3](https://www.rfc-editor.org/rfc/rfc6854.html#section-2)

### Field bodies

| Tags | Production or address obligation | Boundary cases |
| --- | --- | --- |
| Date, Resent-Date | `FieldValues.dateTime` | The witness preserves the original date spelling. Semantic interpretation checks the date, time and zone |
| From, Resent-From · Sender, Resent-Sender | A nonempty mailbox-list for From and a mailbox for Sender. RFC 6854 adds the group-capable alternatives above to the current outer productions | The literal §4.5.2 and §4.5.6 outer alternatives retain their mailbox forms |
| Reply-To, To, Cc, Resent-To, Resent-Cc, obsolete Resent-Reply-To | A nonempty address-list | A group counts as one address even if it has no members. A concrete adapter must consume the whole list |
| Bcc, Resent-Bcc | Address-list, one CFWS, or empty | The obsolete alternatives additionally accept comma-only null slots with independently optional CFWS before each comma and at the end. Both a blank field and a populated field with zero represented mailboxes survive distinctly from field absence |
| Message-ID, Resent-Message-ID · In-Reply-To, References | `FieldValues.messageId`, `FieldValues.references` | Modern reply lists require IDs. Obsolete lists can be empty or mix phrases and IDs. Interpretation discards the phrases |
| Return-Path · Received | `FieldValues.returnPath`, `FieldValues.received` | Includes null paths and a CFWS-only Received prefix. A stamped Received uses the current field-name production. The obsolete one consumes the token prefix alone |
| Keywords · Subject, Comments, extensions | `FieldValues.keywords`, `FieldValues.unstructured` | Obsolete keyword lists allow empty slots. Empty and folded unstructured bodies use the corresponding lexical profile |

`Rule.allows` distinguishes a field's *outer* production from its body's lexical
profile. On receipt, a current field can contain obsolete lexical components.
The §4.5 outer productions add specific alternatives for reply lists, Keywords,
Bcc, Received and Resent-Reply-To. In particular, the published
`obs-received` ends before a timestamp. EID 5867's proposed optional timestamp
is held for document update. The implementation follows the two published
message alternatives, `fields / obs-fields`, with their respective outer
productions. [Dispatch](Fields.lean) · [Field-body coverage and verified errata](../FieldValues/README.md) · [EID 5867](https://www.rfc-editor.org/errata/eid5867)

### Source and interpretation

Each header pairs its raw field with the witness type selected by its name.
`header_of_reads` recovers this evidence for any raw field occurrence.
`Header.interpret?` runs the matching production on that witness.
`Reading.Interpretable` checks successful interpretation across the reading.
For a field with preceding fields `before`, `field_readsAt` transports a
field-value reading to a bounded half-open slice of the original message,
including any folded lines. [Field values](Fields.lean) · [Laws](Thms.lean)

`Layout.hasRecommendedIds` checks for Message-ID and, on a grouped layout,
Resent-Message-ID per resending. A message can satisfy `Reads` while omitting
these recommended IDs. Reply threading, ownership of author mailboxes,
redundant Sender, generation of globally unique IDs and delivery-copy
handling of Bcc require parent, author, transmitter or transport context.
`Reading` exposes the field and address observations for those decisions.
[RFC 5322 §§3.6.2–6](https://www.rfc-editor.org/rfc/rfc5322.html#section-3.6.2)

## Foundation adapter

A concrete IMF grammar must supply the following three components. Their
shared inputs are complete lists of original octets. [Interface](Framing.lean)

1. `framed p f` witnesses that the foundation frames `f.wire` into exactly
   `f.fields` and `f.body` in that order. It must recognize the header line
   boundaries, enforce physical line limits, preserve folds and enforce
   §3.2.2's modern restriction on all-WSP continuation lines. For a present
   body it must recognize §3.5 text lines (including the optional final
   partial line) or the added §4.1 obs-body language on receipt. The
   distinction between an absent separator and a present empty body is exact.
2. `lexicon` implements the nine whole-span leaves of the public field-value
   contract. FWS and CFWS consume their entire production and return empty
   content. This also governs the CFWS-only and null-slot Bcc forms.
   [Lexical contract](../FieldValues/README.md#adapter-for-a-complete-grammar)
3. `address p src result` recognizes a complete §3.4 mailbox, mailbox-list,
   address or address-list, with the §4.4 additions on receipt. It returns
   significant mailbox and group-name octets, preserves groups and member
   order, and discards obsolete null list slots. Meaningful folded or quoted
   spellings remain available in the original source. List results always
   contain at least one actual mailbox or address.

The exact-byte framing, shared lexical and address implementation still needs a
public adapter with these signatures. The RFC 6532 lexical extension and the
field-body library expose the lexical-extension and field-body
boundaries respectively. [RFC 6532 interface](../I18n/README.md) · [Field-value interface](../FieldValues/Contract.lean)

`reads_mono` transports the same reading from one grammar/profile to another
given pointwise inclusion of framing, lexical readings **with their content**,
and address readings **with their ordered group structure**, plus preservation
of permission to use obsolete forms. For `reads_receive` on one grammar, the
lexical inclusion follows from the field-value contract. Only framing and
address inclusion are hypotheses. `simple_of_date_reads` embeds a single-author
Date/From message given an interpreted date, a whole singleton mailbox-list
reading and valid framing of those fields and body. [Inclusion and embedding proofs](Thms.lean)

## Sources and verification

The RFC Editor plain-text SHA-256 digests are
`cb459acca15a2aa895863eaeff6f1d5b9c4ca15578ae3e3706f757787a385969`
for RFC 5322 and
`9f3dee8d37209eabd4dea53b4458599df96fe01f4ed144b948f6bc57fcc3603c`
for RFC 6854. Verified EID 6920 uses the term ASCII in §2.1.
[RFC 5322](https://www.rfc-editor.org/rfc/rfc5322.txt) · [RFC 6854](https://www.rfc-editor.org/rfc/rfc6854.txt) · [EID 6920](https://www.rfc-editor.org/errata/eid6920)

The examples use finite address readings and explicitly framed, single-line
fields. They check whole byte strings, preservation of the trace/resent example across
profiles, negative cases across all possible witnesses of a supplied frame, and
the simple embedding. The audit examines transitive axiom use by the public
modules, fixtures and implementation proofs. [Examples](Examples.lean) · [Audit](Audits.lean)

```sh
lake build --wfail +Silmaril.Formats.Email.IMF.Message.Audits
make check CHECK_TARGETS='+Silmaril.Formats.Email.IMF.Message.Thms +Silmaril.Formats.Email.IMF.Message.Audits'
```
