# Content-addressed email side tables

Import `Silmaril.Formats.Email.CAS.Thms`. An `Index` joins a content store,
a submission lookup and two application address directories. Each relation is indexed by
content key and origin, with a source address and optional application ID in each row.
For example, a sender tuple belongs exactly when
`⟨address, identity⟩ ∈ index.senderRows key origin`. [Definitions](Defs.lean) · [Laws](Thms.lean)

| Query | Source for a row |
| --- | --- |
| `senderRows key (.header .fromAuthors)` | Each From author in the message core |
| `senderRows key (.header .sender)` | The copy's optional Sender field |
| `senderRows key (.envelope tx)` | The non-null MAIL FROM reverse path of submission `tx` |
| `recipientRows key (.header field)` | Each address in the selected To, Cc or Bcc field of this copy |
| `recipientRows key (.envelope tx)` | Each RCPT TO address in the recorded envelope of submission `tx` |

## Identity and provenance

Header and route addresses can have different types. Each directory enumerates
the possible application IDs for one address in the caller's context. The row
membership theorems are equivalences. A known-ID row requires both a source
address in the selected field or envelope and a candidate in the corresponding
directory. An empty candidate list emits one row with the address and `none`.
A null reverse path has no address and emits zero rows. Directory completeness
is relative to the supplied policy. Multiple candidates, aliases, and distinct
directory answers for the same spelling are supported.

Materialization preserves address order and multiplicity, then candidate order
and multiplicity for each address. The membership propositions forget counts
and order. Each envelope belongs to a particular submission even when several
submissions share a key. The caller supplies trustworthy submission records and
chooses the stage of routing or expansion that they describe. Delivery outcomes
remain separate observations in the mailbox schema. [Schema](../Schema/README.md)

## Visibility

The Bcc query reads the retained copy. Absent and present-but-empty Bcc fields
both contribute zero rows. A transport can record an envelope recipient that
appears in none of the display fields. `displayRecipients` concatenates To and
Cc. Its equality theorem permits different content keys, Bcc fields, route
directories and submissions when the visible fields and header directory agree.
An address appearing independently in To or Cc remains visible there.

Callers authorize access to each copy, directory and submission. Access to a
CID or a mailbox placement alone conveys no permission to inspect the sender's
Bcc list, the route log or the underlying bytes. The display projection covers
only its returned rows. The index contains private inputs and belongs behind
the application's access controls.

## Content keys and DASL integration

`ContentKey` specializes the mailbox schema's `SourceKey` to two DASL CID
subtypes. The raw codec (`0x55`) selects exact bytes. The object codec
(`0x71`) selects a decoded email object. A `Schema.Placement ContentKey Flags`
uses its `message` directly for either query. `ContentStore.lookup` can also
supply the `messages` field of a schema store.

To connect a DASL store, pass its digest-verifying block lookup and its email
object decoder to `ContentStore.ofReader`. Supply the RFC message parser as
`Index.parseRaw`. The parser runs only on raw bytes. The decoder implements the
chosen object format. Relating their outputs for two keys requires evidence
from those adapters. The row laws assume neither a canonical object encoding
nor a reversible conversion to the wire source.

Every sender or recipient row witnesses a successful lookup of its own key.
Envelope queries also require the named submission to carry that key.
A missing block or rejected object yields no rows. A present raw source whose
parser fails can still support envelope rows. The lookup contract establishes
referential integrity within a snapshot. The block reader establishes digest
integrity at its trust boundary.

## Checked example

One retained copy has two authors, a distinct Sender, an ambiguous To address,
an unresolved Cc address and a Bcc-only address. Its raw CID and the object CID
are constructed with the repository's SHA-256 function over the two concrete
encodings. A placement of the raw key retrieves its bytes. Two submissions of
that key have different reverse paths and recipient lists. The first repeats
an envelope-only recipient and resolves the Cc address to a route identity.
The fixture's parsers recognize just their respective blocks. [Examples](Examples.lean)

Run the scoped repository checks from the root with the pinned toolchain. The
audit examines transitive axiom dependencies of the definitions, proofs and
examples. [Audit](Audits.lean)

```sh
make check CHECK_TARGETS='+Silmaril.Formats.Email.CAS.Thms +Silmaril.Formats.Email.CAS.Audits'
```

RFC 5321 §§3.3 and 4.5.5 describe the envelope and null reverse path.
RFC 5322 §§3.6.2–3.6.3 cover originators and destination fields, including
Bcc handling across copies. The mailbox schema records the RFC text hashes.
The repository bibliography pins the DASL CID and DRISL specifications.
[RFC 5321](https://www.rfc-editor.org/rfc/rfc5321#section-3.3) ·
[RFC 5322](https://www.rfc-editor.org/rfc/rfc5322#section-3.6.2) ·
[Schema references](../Schema/README.md#references) ·
[DASL CID](https://dasl.ing/cid.html) · [Bibliography](../../../../references.bib)
