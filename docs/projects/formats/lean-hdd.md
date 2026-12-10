# Generate and verify a Lean HDD store

The [generator](../../../tools/lean-hdd/lean_hdd.py) reads a regular file in
page order and writes a sparse, importable Lean store. It uses the public
[`Silmaril.Machine.HDD.Thms`](../../../Silmaril/Machine/HDD/Thms.lean) API. The
same tool verifies the generated directory against a supplied byte source.
Use Python 3.11 or later and the repository's pinned Lean toolchain. The
verifier carries its small unkeyed BLAKE3 implementation, so no Python package
installation is required.

```sh
python3 tools/lean-hdd/lean_hdd.py generate input.bin build/hdd/Example \
  --name Example --page-size 1024 --leaf-bytes 65536 --fanout 8 \
  --source-id example-v1 --provenance producer=example
python3 tools/lean-hdd/lean_hdd.py verify input.bin build/hdd/Example
```

The output directory must be new. The store name starts with an ASCII
capital and otherwise uses ASCII letters, digits and underscores. Source ID
defaults to the input's basename. Supply a stable ID to reproduce output
across different input names. Use repeated `--provenance key=value` arguments
to record upstream releases, toolchains or other producer metadata.

## Geometry and Lean imports

A core sector is a power of two bytes. The page size is configurable,
including 512, 1024 and 4096 bytes. The leaf span is independently configurable
as a power-of-two number of pages. Its default is 64 KiB, or one page when the
page is larger. Keeping the leaf span fixed allows comparisons across page
sizes. Fanout is a maximum of at least two. Each branch module groups a
power-of-two number of child slots, using the largest power of two at or below
the setting, so the generated terms use the binary core constructors.

Auto layout selects tiny when the input fits within one leaf span. Tiny
stores have a root and one independently importable leaf, including an empty
structural leaf for a zero-byte file. The leaf's tree height is the smallest
that fits the source pages. The hierarchical layout uses aligned leaf and
branch spans up to the root. It can also be selected explicitly for a short
file with `--layout hierarchical`. The root has at most the configured
fanout in named children. Zero pages have no Nat declarations, and zero
hierarchical subtrees have no modules. Sparse terms use `Tree.zero` at the
largest aligned empty spans. The generator keeps at most one leaf's values
and the active ancestors' child summaries in memory.

The root module is `Generated.LeanHdd.Example`. Its `file` is an HDD `File`
with exact `fileLength`. Leaves are named `Leaf_<index>` and branch tiles
`Tile_<level>_<index>` under the root module, with eight digits for indices
and two for levels as minimum widths. Names are determined by aligned slots.
A nonzero page's `page_<index> : Nat` is its little-endian value and has a
corresponding bounded `sector_<index>`. The partial last page implicitly
has high zero bytes. The root owns logical EOF and exposes file length,
in-file range and EOF theorems.

Each module exports `tree` and range bindings over its local tree. A binding
takes a local offset and nonempty count inside the indicated physical span.
A leaf binds those reads to a named sector's clipped window or to zeros.
A branch or root routes them to the corresponding child's range or to
zeros. A client can compose the bindings with the core's adjacent-range and
packed-tile laws to certify a cross-page or aligned read. The proof of each
binding uses only the local binary splits and does not unfold child trees.

`Registry.jsonl` lists artifacts in dependency order, so the listed Lean
sources can be compiled in order. See the [kernel integration test](../../../tests/tools/lean-hdd/test_lean_hdd.py)
for a runnable example using separate build output and independent imports.
Keep binary input and Lean caches outside the generated source directory.

For the 1,208,128-byte SQLite pilot size with 1,024-byte pages, the default
64 KiB leaf span produces 1,180 pages, 19 leaf modules and three branch
modules. A dense synthetic input at that size produced about 4.2 MiB of Lean
source, with a largest leaf source of about 226 KiB. Each page declaration is
an at-most 8,192-bit `Nat` literal. The generator streams page input and keeps
one leaf's page values plus active ancestor summaries in memory. These figures
are planning measurements, not generated fixture content.

## TOML schema version 1

All manifests use `schema = "silmaril.lean-hdd"` and `schema_version = 1`.
`Store.toml` is the `store_tree` root. Each emitted tile has a sibling TOML
file with kind `branch` or `leaf_blob`. Here a leaf blob describes the bytes
encoded in Lean source. Its payload is represented by the leaf's declarations.
The tables record names, kinds, module and source paths, tree level and
height, and logical byte size and nonzero counts. All paths are
relative to the generated store. Half-open logical ranges use zero-based page
and byte coordinates. Partial final pages end at exact EOF in the byte ranges.

- `Store.toml` records the whole-file BLAKE3, layout options, registry path,
  source identity, provenance, and the zero-padding interval from EOF to the
  end of the last page. The file's zero-tailed reader also returns zero
  beyond that interval, including beyond physical tree capacity.
- Ordered `ranges` in the root and branches partition their logical page
  ranges into child nodes and contiguous zero gaps. The empty tiny root
  references its zero-length leaf. A leaf's `ranges` include nonzero pages
  with their declaration names, lengths, counts and BLAKE3, plus contiguous
  zero-page gaps. Each leaf's BLAKE3 covers its exact logical byte extent.
- `Registry.jsonl` names modules, source and metadata paths, and fully
  qualified theorems. A binding gives the theorem's physical page interval
  including any unused capacity past EOF. Its target names a child module
  or a sector when applicable. Version 1 emits theorems in the source modules,
  with a reserved `theorem_modules` list for a profile that emits separate ones.

BLAKE3 digests cover raw source bytes in original order, including logical
zeros. They exclude padding. They are plain digests. This schema defines no
CID, Merkle encoding or interoperable CAS hash for a tree node or source
module. Any such extension needs a specified encoding and a new profile or
schema version. Readers can discover the schema and paths from the root.
Exact verification requires the canonical encoding of every generated file,
so extending it requires the corresponding generator and verifier.

## Verification boundary

The verifier uses the manifest's layout and label settings to regenerate
the canonical output from the supplied source. It compares the full path
inventory and every file byte, including manifests, Lean source and the
registry. Input and file comparison use bounded reads. Regeneration uses
temporary disk space proportional to the generated directory. The source
and output must be quiescent while verifying.

External verification relates the supplied byte file to the generated
source. The caller establishes the source's identity or provenance. Lean
checks the named values, sparse routing, and file observations of the
generated declarations. It has no access to the external byte file when
checking these facts.

```sh
python3 tests/tools/lean-hdd/test_lean_hdd.py
lake build --wfail +Silmaril.Machine.HDD.Thms
lake env python3 tests/tools/lean-hdd/test_lean_hdd.py --kernel
```
