# Reading an initialized SQLite file and its freelist

The normative reference is the [SQLite database file format](https://www.sqlite.org/fileformat.html),
especially [the header](https://www.sqlite.org/fileformat.html#the_database_header)
and [the freelist](https://www.sqlite.org/fileformat.html#the_freelist).
The names below are relative to `Silmaril.Formats.Sqlite.File`.

## Choose the observation

1. When the page size is unknown, use `Header.Raw.readFrom?` for an exact
   100-byte read at an offset in a partial byte source. `Header.Raw.read?`
   also checks the visible extent of a `View.Ops` prefix. A missing byte
   fails. `Raw.project?` applies the existing header admission rules.
   `Raw.validate?` retains the original alongside the interpretation.
2. With one-based full pages, `Header.readPageOne?` checks the supplied
   width against the returned length and the decoded size. The two-byte
   field 1 denotes 65536 bytes. Byte 20 reserves a trailer on **each**
   storage page. The remaining usable prefix must contain at least 480 bytes.
3. With a known byte extent, `Header.counts?` returns logical then physical
   count. A current nonzero count at 28 takes precedence when the words at
   24 and 92 agree. Otherwise the physical count supplies the logical count.
   Partial pages and a current count larger than the physical count fail.
   With unknown extent, `inHeaderCount?` can report an authoritative word
   but cannot establish that those pages exist. `File.read?` handles the
   separate zero-byte, uninitialized case.
4. Bind the descriptor and logical count to the same source before using
   `Freelist.OnPages`. For a parsed `Image`, `Image.pageRead` exposes
   logical pages. `PageRead.Source.pages` on its underlying bytes can
   expose additional complete pages. `PageRead.HasCount` alone says
   nothing about a partial trailing page. `PageRead.Consistent` constrains
   successful reads but permits missing pages.

## What is recognized

Soundness means every returned value satisfies the stated relation.
Completeness means every related value is returned, on the stated domain.

| Relation | Domain and result |
| --- | --- |
| [Raw bytes, natural, prefix](../Header/Raw/Thms.lean) | Both directions, including invalid syntax. The byte codec requires exactly 100 bytes. The big-endian natural codec pads on the left and rejects values at or above 256¹⁰⁰. |
| [Header and counts](../Header/Paged/Profiles.lean) | Both directions for prefix observation, page-one observation at a supplied width and descriptor counts. [Image admission](../Header/Count/Thms.lean) also requires the existing header parser on the same source. |
| [Integrity projection](../Header/Integrity/Thms.lean) | Given an observed raw prefix, `Integrity.HeaderAt` is equivalent to the fixed magic and fractions together with equality to the projection. Its count is the raw word. |
| [Local trunk](Trunk/Thms.lean) | Both directions for `FreelistTrunk.At` with at least eight usable bytes. Projecting a size-indexed trunk intersects the general predicate with capacity. |
| [Ordered chain](Chain/Thms.lean) | Both directions on parsed images, or given eight usable bytes and the header freelist count bounded by the logical count. Each link contributes one trunk and its ordered leaves. The chain reaches zero, all IDs are distinct and eligible, and the total matches offset 36. |
| [Full pages and membership](Paged/Profiles.lean) | Both directions on parsed images. Equivalent logical page observations preserve header, logical count and traversal result. Projection to a set loses order, roles and multiplicity. |
| Legacy compatibility | The reader is complete for the unused-slot restriction on parsed images. It does not enforce that restriction or check tail zeroes. |

The local syntax `FreelistTrunk` keeps the next link and active leaf array.
The wire count must equal the array size. Unused bytes and free leaf bodies
are outside this projection. With U usable bytes, the array has ⌊U/4⌋ complete
words. The first two are control words. Modern writers avoid the final six
**array slots** for pre-3.6.0 readers. `LegacyUnused` bounds the active count
and `LegacyZero` observes the six words separately. Neither condition
reserves any database page numbers.

The interpreted file header also loses information. For example, distinct
nonzero incremental-vacuum words can become the same Boolean. Use the raw
header for exact re-encoding. These results characterize pure observations
and the existing admission policy. They do not establish global ownership
against live trees, SQLite engine equivalence, a coherent host snapshot,
[WAL resolution](https://www.sqlite.org/wal.html) or
[atomic commit](https://www.sqlite.org/atomiccommit.html).

## Recheck

From the repository root with the pinned Lean toolchain, run

```sh
lake build --wfail +Silmaril.Formats.Sqlite.File.Header.Raw.Checks \
  +Silmaril.Formats.Sqlite.File.Header.Count.Checks \
  +Silmaril.Formats.Sqlite.File.Header.Integrity.Checks \
  +Silmaril.Formats.Sqlite.File.Header.Paged.Checks \
  +Silmaril.Formats.Sqlite.File.Header.Paged.Profiles \
  +Silmaril.Formats.Sqlite.File.Freelist.Trunk.Checks \
  +Silmaril.Formats.Sqlite.File.Freelist.Chain.Checks \
  +Silmaril.Formats.Sqlite.File.Freelist.Paged.Checks
```
