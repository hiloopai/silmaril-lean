# Content addressing

[Documentation home](README.md) · [Data formats and storage](projects/formats/README.md)

Start with [DASL and content-addressed storage](atproto-dasl.md) for the abstract model.
The [content arenas guide](projects/formats/content-arenas.md) explains how maps, trees and Git share a store.

## Names and encodings

- [Artifact names](artifact-naming.md) and [JSON object names](artifact-json-naming.md)
- [AT Protocol identifiers and blobs](atproto-identifiers-blobs.md),
  [DASL languages](atproto-dasl-languages.md), [typed encodings](atproto-dasl-encodings.md)
  and [DRISL debug views](drisl-debug.md)
- [Retrieval URLs](rasl.md), [streaming archives](dasl-star.md), [FISL](dasl-fisl.md),
  [MASL and Web Tiles](dasl-masl.md) and [file inodes](dasl-file-inode.md)

## Trees and collections

- [AT Protocol Merkle search trees](atproto-dasl-mst.md) and
  [Prolly blocks](atproto-dasl-prolly.md), with [bounds](atproto-dasl-prolly-bounds.md),
  [operations](atproto-dasl-prolly-operations.md) and [publication](atproto-dasl-prolly-publication.md)
- [Finite collections](dasl-finite-collections.md), [partitions](dasl-partitions.md),
  [index sequences](dasl-index-sequences.md) and [string-keyed maps](atproto-dasl-string-object-map.md)
- [Linked sets](atproto-dasl-linked-set.md), [name-ordered links](atproto-dasl-name-link-set.md)
  and [short keys](atproto-dasl-short-key-set.md)
- [Sparse bitmaps](atproto-dasl-sparse-bitmap.md), [integer sets](atproto-dasl-sparse-int-set.md)
  and [range sets](atproto-dasl-sparse-range-set.md)

## Syntax and graphs

- [S-expressions](dasl-sexpressions.md), [logic syntax](dasl-logic-syntax.md),
  [assumption sets](dasl-prolly-set-names.md) and [HOL judgments](dasl-hol-prolly.md)
- [String diagrams](dasl-string-diagrams.md), [call graphs](dasl-call-graph.md),
  [WAC compositions](dasl-wac-graph.md) and [e-graphs](dasl-egraph-bridge.md)

## Git objects and snapshots

- [Native objects](git-native.md), [DASL objects](git-dasl.md) and [name translation](git-translation.md)
- [Git arena](git-arena.md), [readers](git-arena-readers.md), [traversal](git-arena-graph.md),
  [equality](git-arena-equality.md) and [collision policies](git-oid-collision.md)
- [Filesystem snapshots](git-filesystem.md), [readback](git-filesystem-readback.md)
  and [native fixture](git-filesystem-native-fixture.md)
