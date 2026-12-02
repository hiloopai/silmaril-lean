# Exact IMF source windows and division of work

Import `Silmaril.Formats.Email.IMF.Wire.Source.Thms` and open
`Silmaril.Formats.Email.IMF.Wire.Source`. Keep the original `ByteArray`.

1. `frame? enc profile src` checks the whole physical representation and returns the existing `Message.Frame`. Field dispatch and message validity are subsequent operations.
2. `headerSpan frame`, `bodySpan? frame` and `fieldBodySpan? frame occurrence` give absolute half-open byte windows. Occurrences count from zero in original order. Pass the window and the **same source** to `slice?`. A missing body yields `none`. A separator at EOF yields a present, zero-length span.
3. `ReadsAt reads src span value` applies an existing whole-octet production to a checked window. It composes with pointwise grammar inclusion. `readSimpleAt? src span` executes the existing simple ASCII addr-spec reader. Its successful result embeds as one modern mailbox-list reading of the entire slice and survives refinement to receipt. Callers selecting a From or To field must check the field tag and apply that field's production. Leading WSP, comments and a display name are outside the simple reader.
4. Use `Message.Includes` for refinements of whole grammars and `Message.reads_mono` to transport readings. `Wire.address_language_strict` proves proper inclusion of the modern address language in receipt for each encoding. The same normalized reading can have several wire spellings. Only source windows and frame reassembly promise exact octets.

## Public interfaces and ownership

Each row owns its directory under `Silmaril/Formats/Email/` and the matching proof directory. The interfaces already coexist on main. Parallel extensions import the indicated public headers. Use a separate composition change when two owners' APIs must meet.

| Owner | Imports and handoff | Standards and profile boundary |
| --- | --- | --- |
| IMF/FieldValues | Defines Profile, Lexicon, Production and typed field-body surfaces. Consumers supply lexical witnesses. | RFC 5322 §§3.2–3.3, 3.6.1, 3.6.4–8 and §§4.1–3, 4.5. Date interpretation includes calendar checks. |
| IMF/Message | Imports FieldValues. Owns Frame, RawField, Grammar, Includes, whole-field dispatch, order and cardinality. | RFC 5322 §§3.5, 3.6.1–8, 4.5.1–8. RFC 6854 §§2–3 is a distinct originator edition. Keep modern generation, receipt and successful semantic interpretation as separate claims. |
| IMF/Wire and Wire/Source | Wire implements Message.Grammar using FieldValues and I18n. Source adds checked byte windows using Prelude.Span. | RFC 5322 §§2.1.1–2.3, 3.2.1–5, 3.4, 3.4.1, 3.5 and §§4.1–4.4. CRLF framing, 998-octet hard ceiling, distinct 78-character recommendation. The relational address grammar covers quoted words, groups, routes and obsolete lists. The simple reader covers nonempty ASCII atext labels separated by dots on either side of exactly one @. |
| IMF/I18n | Owns the alphabet extension. Wire provides the concrete lexical realization. | RFC 6532 §§3.1–3.4. Direct UTF-8 and obsolete receipt are independent axes. The simple reader excludes both extensions. RFC 6531 §§3.2–3.4 governs SMTP capability, envelope syntax and the MAIL parameter outside stored IMF syntax. |
| Mime/Transfer, Mime/Entity, Mime/EncodedWord | Transfer owns carrier/CTE domains. Entity composes transfer with MIME headers, multipart and embedded-message hooks. EncodedWord owns context-specific display. Eml supplies the recursive IMF hook. | RFC 2045 §§3–5, 6.1–8, 7–9. RFC 2046 §§4, 5.1–5.2. RFC 2047 §§2–7. RFC 6532 §§3.5–3.7. Keep raw encoded and decoded payloads distinct. Unknown types/CTEs retain opaque dispositions. Extension-parameter interpretation, RFC 6533 reports and arbitrary charset semantics require separately specified handlers. |
| Schema | Owns message, envelope, submission and mailbox placement types. Parametric in semantic address and body types. Dasl and CAS import Schema. Integration supplies checked placements and content lookup. | Header address roles describe the stored copy. SMTP envelope recipients and a missing, empty or populated Bcc have separate meanings. Mailbox state carries placement information. SMTP, IMAP and POP exchanges require their own future modules. |
| Dasl, CAS, Integration | Dasl specifies parsed-only and parsed+raw object layouts using Formats.Dasl primitives. CAS owns side relations. Integration joins validated projections, blocks and schema placements. Eml supplies the concrete parse/project hook. | Parsed-only supplies no raw-file witness. Parsed+raw fidelity requires verified object and raw blob lookups, exact source octets and projection agreement. Index sender/recipient with the email CID and the specific header or envelope role. |
| Eml | Imports the component headers and owns whole-file composition and the executable plain subset. | A framing success gives physical structure. A whole-file claim needs the field, interpretation, MIME and profile premises of the named reading. General parsing, charset conversion and extension semantics remain scoped as specified in the public ledger. |

For separate work, extend structured field witnesses in FieldValues, field dispatch in Message, and byte recognition in Wire. Alternative MIME handlers can be developed against Entity's hooks. Schema or CAS work can use Integration's typed projections independently of recognizer changes. Wire/Source has no dependency on any of those downstream consumers.

[Whole-file ledger and exact exclusions](../../../README.md) · [Wire productions and verified errata](../README.md) · [Field values](../../FieldValues/README.md) · [Message dispatch](../../Message/README.md) · [Internationalization](../../I18n/README.md)

## Pinned sources

SHA-256 identifies the RFC Editor plain-text edition linked on each row. Section numbers above use those editions. The wire ledger records the verified corrections to RFC 5322.

| Edition | SHA-256 |
| --- | --- |
| [RFC 5322](https://www.rfc-editor.org/rfc/rfc5322.txt) | `cb459acca15a2aa895863eaeff6f1d5b9c4ca15578ae3e3706f757787a385969` |
| [RFC 6854](https://www.rfc-editor.org/rfc/rfc6854.txt) | `9f3dee8d37209eabd4dea53b4458599df96fe01f4ed144b948f6bc57fcc3603c` |
| [RFC 2045](https://www.rfc-editor.org/rfc/rfc2045.txt) | `9bb251635dd37fda97dcce6c08dea019432117a0f1e389051d2ecbf7b76350b0` |
| [RFC 2046](https://www.rfc-editor.org/rfc/rfc2046.txt) | `7ac4096b9263e11a704f06892638258ac1ddc0394dd75ffdc171e7b5ba0123e0` |
| [RFC 2047](https://www.rfc-editor.org/rfc/rfc2047.txt) | `f3b1356151ae24d616076880115c5ac0c313a88bcbe76d32d0cacf4b5f24f01d` |
| [RFC 6531](https://www.rfc-editor.org/rfc/rfc6531.txt) | `4f48303f7b7659d0b3149730b51a03d59799a95b4d2ca7d913533f97b9db4b40` |
| [RFC 6532](https://www.rfc-editor.org/rfc/rfc6532.txt) | `154317842bdd99e2030117a808d2d74039932d1c1c3d4b014cc865069066c6cb` |
