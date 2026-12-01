# Semantic email and mail stores

Import `Silmaril.Formats.Email.Schema.Thms` for the schemas and their laws.

- **Message.** `MessageCore Address Time Body` holds authors, origination time and body. Embedding a core in `Message Address Time Body Extra` and projecting it back recovers the core. An optional header record adds destination fields, sender, reply addresses, subject, Message-ID and an application extension. Bcc distinguishes absence, an empty field and a populated field. [Defs.lean](Defs.lean)
- **Routing.** A submission pairs a message key with an independent envelope. The envelope can have a null reverse path. A delivery observation carries a proof that its recipient occurs in that envelope. Separate observations can record different outcomes for recipients of the same submission. [Defs.lean](Defs.lean)
- **Identity.** Applications supply the message key and content lookup. An application that retains both raw and semantic sources can use `SourceKey RawKey SemanticKey` as its key type. Multiple keys can resolve to the same content. The worked example has two distinct raw byte strings and a semantic key for one report. The correspondence is explicit fixture data. [Examples.lean](Examples.lean)
- **Location.** A location identifies an account, inbox or named mailbox, UID epoch and UID. Each mailbox has a finite list of placements in strictly increasing UID order. Message keys may repeat. Lookup checks the epoch before searching. A store may represent missing content, and `Store.Resolved` expresses that every placement resolves. [Store.lean](Store.lean)
- **Flags.** The store accepts an application-defined flag collection. `Flag Keyword` supplies common system flags and custom keywords. The read-after-write law covers the target, missing placements, stale epochs and every other location. Updating flags preserves content lookup and the POP snapshot. [Thms.lean](Thms.lean)
- **Views.** An IMAP adapter can read an account's named mailbox, its epoch and its ordered UID/key/flags rows. The POP projection chooses the entire inbox in its stored order. It assigns consecutive one-based positions even across gaps in UIDs and preserves repeated message keys. [Store.lean](Store.lean) · [Thms.lean](Thms.lean)

## Adapter boundaries

A wire adapter can supply parsed addresses, timestamps, bodies and additional fields. It owns header syntax, normalization, duplicate-field handling and the interpretation of raw bytes. A DASL adapter can supply source keys and the content resolver. The library assumes no injectivity, digest scheme or serialization for either representation.

The envelope describes routing after the caller's choice of address expansion. SMTP acceptance, retries and session transitions belong in a transport model. A store profile supplies IMAP name matching (including spellings of INBOX), UIDNEXT, durable UID allocation and epoch changes across snapshots. POP visibility, octet sizes, UIDL strings, session locking and deletion belong in the POP adapter. Selecting the whole inbox is a projection policy.

## Checking

From the repository root, use the toolchain in `lean-toolchain`. The audit target imports the examples and rejects transitive axiom dependencies outside the repository policy.

```sh
lake build --wfail +Silmaril.Formats.Email.Schema.Audits
make check CHECK_TARGETS='+Silmaril.Formats.Email.Schema.Thms +Silmaril.Formats.Email.Schema.Audits'
```

## References

SHA-256 values identify the linked RFC Editor text editions.

- J. Klensin, *Simple Mail Transfer Protocol*, RFC 5321 (2008), §§2.3.1, 3.3 and 4.5.5. `7d560eddff1b213c17d4e1e5f95005728b2f05bc2b3947f0fcc91717c6707634`. [Text](https://www.rfc-editor.org/rfc/rfc5321.txt)
- P. Resnick, *Internet Message Format*, RFC 5322 (2008), §§3.6.1–3.6.5. `cb459acca15a2aa895863eaeff6f1d5b9c4ca15578ae3e3706f757787a385969`. [Text](https://www.rfc-editor.org/rfc/rfc5322.txt)
- J. Myers and M. Rose, *Post Office Protocol – Version 3*, RFC 1939 (1996), §§4, 5 and 7. `1c02e8a3208e33416807597629dfab693354359563d4ae1a9b242374e05886c9`. [Text](https://www.rfc-editor.org/rfc/rfc1939.txt)
- A. Melnikov and B. Leiba, *Internet Message Access Protocol (IMAP) – Version 4rev2*, RFC 9051 (2021), §§2.3.1, 2.3.2 and 5.1. `acf52a50eb748ea21b5ffdcb31c761d3fbba6242d53d4f53c2555de039c5c3cf`. [Text](https://www.rfc-editor.org/rfc/rfc9051.txt)
