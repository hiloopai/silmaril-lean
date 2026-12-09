# Linux proc pagemap observations

Import `Silmaril.Formats.Linux.Pagemap`. The API lives in the namespace of the
same name.

- Use `WordCapture.whole bytes fileOffset` for a complete buffer, or supply a
  `WordWindow` to select a span within it. File offsets and selected lengths
  must be multiples of eight. Pass the producer's byte order and use
  well-formed `KBytes` with correct length caches.
- Call `ProcFile.pagemap.parseList`, `ProcFile.kpageflags.parseTree`,
  `ProcFile.kpagecount.parseMap`, or `ProcFile.kpagecgroup.lookup` with the
  byte order and capture. Each of the four selectors supports all these
  views. List and tree tables use absolute record indices. The Option-map
  and direct lookup accept a `VirtualPage` for pagemap or a `PFN` for the
  other files. Direct lookup validates the window and reads only the
  requested record. The ABI spells the cgroup path `/proc/kpagecgroup`.
- Use `PageTableState.parse` to join files. Supply the PID, base page shift,
  byte order, and pagemap `Context` in `PageTableCapture.metadata`. The
  context applies to every pagemap window. Use UFFD mode `.unknown` when
  the mode varies across VMAs or is unknown. Use `metadata.virtualPage`
  to query by virtual byte address.

## Proc contents as a word tree

`WordLayout.ofCapture` groups the bytes of one request into a
`Prelude.Layout UInt64`. The layout's extent counts the exact number of
requested records. Its indices are relative to the window, and `first` gives
the absolute record key. Use `WordLayout.ofByteLayout` for a sparse byte
tree or `WordLayout.group` with the logical byte extent and an indexed byte
reader. Each word reads eight positions in order. Bytes may cross any page
boundary, and a request may start at a different offset from its source.
Both paths apply the same validation for alignment and containment.

`ProcFile.wordRecords` decodes the slots in key order, keeping vacant slots as
`none`. `ProcFile.lookupWords` follows one path through the tree. It reports
`.occupied` for a captured word, including literal zero, `.vacant` if any
byte of that record is missing, and `.pastEnd` for keys outside the request.
Logical extent excludes backing storage padding. A capture with large gaps
can use the disjoint window API below to avoid building a slot for each gap.

`ProcFile.wordRecords_eq_parseList` and `ProcFile.lookupWords_eq_lookup`
prove agreement with the packed `KBytes` parser. The sequence equality wraps
each dense record in `some`. The lookup equality uses the option-valued
projection, and `WordLayout.group_lookup` describes all three lookup outcomes.
For another dense byte tree, supply its verified length and indexed byte
agreement to `WordLayout.group_records_eq_parseList` and
`WordLayout.group_lookup_eq_lookup`. For example, a `FamilyTree` byte reader
can use `get` with the bound from its capacity and the pointwise law
`get_eq_toBytes`. Pass the logical extent separately for a padded tree.

Word leaves use `UInt64`, the element type of `KWord64`. A dense run can use
`KTokens.ofList` at the ordered word boundary, after establishing that every
slot in the run is occupied. Keep its absolute origin in the surrounding
layout. Any adapter that groups bytes with the checked LE or BE `KWord64`
converters can use `WordBytes.wordSpec` on each complete eight-byte group as
the agreement contract. Use the existing `interpret` with the capture's
`Context` after decoding a pagemap word, and use `observedPFN` when a
physical frame key is needed.

## Joining proc observations

Each source accepts multiple disjoint windows at independent origins. Supply
each list in increasing offset order with every window starting at or after
the previous window's end. Empty windows must obey that rule and cover no
keys. Overlap or out-of-order input fails with the file and ordering error.
After parsing, queries binary-search a source's window array and index into at
most one dense record array. Storage is proportional to the captured windows
and records, including for large gaps.

`lookupPage` returns `none` for an uncaptured virtual page. A captured zero
word returns its raw record and unmapped interpretation. Each page contains the
raw entry, its interpretation or error, and an optional physical backlink.
Only a disclosed present PFN supplies that backlink, including PFN zero.
`lookupPhysical` and the individual `lookupKPage*` methods accept PFNs
directly. Every physical source independently reports `.observed record`,
`.outOfWindow`, `.uncaptured`, or `.unavailable` (for example, if
`CONFIG_MEMCG` is disabled). An empty captured source is out of window for
every PFN. Zero words and opaque flag bits are retained. Use `.toOption`
when the reason for absence can be discarded.

The result describes proc samples. Different files or windows may have been
read at different times. Virtual aliases can share a PFN key and the joined
sample establishes no unique inverse mapping. The API covers supplied
pagemap and kpage record bytes only. Proc I/O, atomic snapshots, in-memory
page tables, and underlying page bytes are outside this model. Linux's
`PAGEMAP_SCAN` ioctl is a separate interface.
[Linux pagemap guide](https://docs.kernel.org/admin-guide/mm/pagemap.html)

See [Entry](Entry.md) for the pagemap interpretation profiles and
[KPage](KPage.lean) for PFN record semantics. [Examples](Examples.lean)
and [word-tree examples](WordLayout/Examples.lean) check worked captures by
kernel reduction. Build them with
`lake build --wfail +Silmaril.Formats.Linux.Pagemap.Examples +Silmaril.Formats.Linux.Pagemap.WordLayout.Examples`.
