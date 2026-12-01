# Verified email mailbox queries

Import `Silmaril.Formats.Email.Integration.Thms`. A snapshot uses one untrusted
`Wire.Cid → Option ByteArray` block reader for both the mailbox store and the
CAS index. A caller supplies accounts, submissions and the header and route
address directories. [Adapter](Defs.lean) · [Query and fidelity laws](Thms.lean)

| Placement key | Input to the CAS header query |
| --- | --- |
| Raw CID | Read the exact octets, verify the raw CID and run the IMF hook. |
| Object CID, bare link | Verify the object block, follow its raw link, verify the target and run the hook. |
| Object CID, parsed | Verify the object block and use the stored core or structured message. |
| Object CID, parsed with raw link | Use the verified object's stored view. Following the link gives a separate exact-source observation. |

Both CID checks enforce the SHA-256 input bound. Object lookup verifies the
DAG-CBOR CID of the returned bytes, decodes with the email DASL codec, and checks
that the recovered object canonically encodes to those very bytes. The
`objectAt?_iff` witnesses include the block returned by this reader. Digest
equality between different blocks is never used to infer byte equality.
[Object codec and profiles](../Dasl/README.md)

## IMF hook

The [whole-file adapter](../README.md) supplies `Eml.hook` for the supported plain-text profile. For a different profile, supply `ImfHook Tree` with `parse : ByteArray → Option Tree` and
`project : Tree → Option Dasl.Mail`. Here `Mail` is
`Schema.Message String Int64 String Unit`. The accepted relation is exactly
`∃ t, parse bytes = some t ∧ project t = some m`. Either stage may reject.
The IMF implementation supplies field interpretation, UTC seconds, decoded
body text and the supported header projection. A failure suppresses semantic
queries on that source. A verified raw placement can still join its submission
for transport queries. [Semantic schema](../Schema/Defs.lean)

`Parsed.FaithfulTo` compares this interpretation of supplied bytes with the
stored detail and body policy. For a linked pair, `Snapshot.faithful_iff`
requires the raw key to resolve and its parsed message to project to the whole
stored view. For a faithful structured pair, each header role yields the same
ordered CAS rows at the object key and its raw key. Core detail retains From
authors and drops Sender, To, Cc and Bcc. A stored header remains queryable
when its raw block is unavailable or the hook disagrees. Exact bytes come
only from a verified raw lookup. [Fidelity predicates](../Dasl/Defs.lean)

## Query observations

`senderAt` and `recipientAt` first resolve the account, mailbox, epoch and UID.
Each membership equivalence witnesses the placement and its content key. For
header roles it also supplies the projected field and a header-directory
candidate. For envelope roles it supplies readable content, the submission
with the requested transaction ID and placement key, the MAIL FROM or RCPT TO
observation and a route-directory candidate. A raw link inside an object
does not transfer a submission between the two keys. Trust in submissions,
identity-directory policy and authorization remain application inputs.
[CAS role and candidate semantics](../CAS/README.md)

The four `*_eq_nil_iff` query laws characterize empty results even with
partial mailboxes and stores. Every observed address yields a row, including
an unresolved address. A null reverse path yields zero sender rows.

## Checked fixture

One inbox files three content keys. The source contains a CRLF body. The
objects store the LF projection, and the structured pair links the 80 source
octets. Its To address resolves to two candidates. The raw-key submission
records a distinct reverse path and an expanded envelope recipient. Supplying
the decodable core block under the pair CID fails object lookup. Supplying it
under the raw CID leaves the pair readable and makes its linked fidelity fail.
[Examples and pinned binary CIDs](Examples.lean)

| Content | Bytes | CIDv1 (base32) |
| --- | ---: | --- |
| Exact message | 80 | `bafkreidhc5qipdpnvq7y5b5kioyb2adg3is4bmrbp5ph2hgt4j2agpgjhm` |
| Parsed core | 39 | `bafyreiezks3bboibvwsdvlr7zoulw2hxnp4o67hjyo4up3ezwsvzlnm5ue` |
| Structured pair | 129 | `bafyreih5h2gluazipmfj56tyidbwyse6lsrlr653ujdfgvbm5xtuqn7f5e` |

```sh
lake build --wfail +Silmaril.Formats.Email.Integration.Audits
make check CHECK_TARGETS='+Silmaril.Formats.Email.Integration.Thms +Silmaril.Formats.Email.Integration.Audits'
```
