# Native bit and byte-vector foundation

This scoped foundation starts from `origin/main` at `cff6ae02ea` and is intentionally opt-in. Its public definitions are in [`Silmaril/Prelude/ByteVec/Defs.lean`](../../Silmaril/Prelude/ByteVec/Defs.lean), laws in [`Silmaril/Prelude/ByteVec/Thms.lean`](../../Silmaril/Prelude/ByteVec/Thms.lean), and boundary examples in [`Silmaril/Prelude/ByteVec/Tests.lean`](../../Silmaril/Prelude/ByteVec/Tests.lean).

## Public representation and seam

`ByteVec n` is the reducible alias `BitVec (n * 8)`. `PackedBits` is `Sigma BitVec`, and `PackedBytes` is `Sigma ByteVec`, so each dependent tag records its measured width. The API uses native `BitVec` values directly, with the three aliases above as its public representation.

The `Silmaril.Span.Relative` type is the only slice seam. Bit-vector spans measure bits, byte-vector spans measure bytes, and both checked forms return `Option`. Proof-taking forms require `span.Fits width`, including the valid empty span at the upper boundary. Byte zero is the low eight bits. `BitVec.join` puts its first argument in low bits through the explicit native append cast.

The constructors provide native modulo wrapping, exact checked `Nat` bounds, a named proof-taking `ofNatLT` constructor, `toNat` laws, named width casts, Fin-indexed byte lookup, checked lookup, and checked/proof-taking slices. Named list laws cover low-first join composition, relative slicing, and Fin-indexed byte lookup. `ByteVec.join` uses native bit join with an explicit `(lo + hi) * 8` cast. List and `ByteArray` conversion keeps an explicit exact length. Proof-taking and checked inverse laws cover both list and array representations. `PackedBytes.ofBits?` checks divisibility by eight before the width cast, and its theorem records the payload round trip.

## Coordination seams

The stream coordination uses the existing `Silmaril.Prelude.Span.Defs` API. Public contained slices take `r : Span.Relative` and `r.Fits n`, with `r.length` as the result width. Bit-vector spans measure bits and byte-vector spans measure bytes. The empty span at `n` is valid and is covered by the focused tests. No Memory or Cellwise import is needed.

The downstream [`Silmaril/Prelude/PossibleString/PackedSlice/Defs.lean`](../../Silmaril/Prelude/PossibleString/PackedSlice/Defs.lean) API currently uses absolute addresses and `PackedNat (8 * s.length)`. The existing [`Silmaril/Prelude/Span/NBytes/Defs.lean`](../../Silmaril/Prelude/Span/NBytes/Defs.lean) file is present on `main` and is a downstream `Span.Absolute` adapter, though it is outside held reference #7541. A future adapter can re-base an absolute span through `Span.Absolute.Within`, `Span.Relative.erase`, and `Span.Relative.reconstruct`, then transport widths explicitly with `Nat.mul_comm` between `8 * n` and `n * 8`. The bounded-tree migration seam is [`Silmaril/Prelude/NTree/BoundedDefs.lean`](../../Silmaril/Prelude/NTree/BoundedDefs.lean), whose `NBytesOf` index carries cached byte length and well-formedness. These downstream migrations remain outside this PR.

The fixed-stream boundary is documented in [`docs/projects/fixed-streams.md`](fixed-streams.md). `FixedBits.bitVecEquiv` and `FixedBits.packedWordEquiv` are whole-word MSB-first views. `FixedBits.packedLEEquiv`, `PackedLog`, and `PageContent` use address zero at the low byte lane while retaining MSB-first order inside each byte. The existing `FixedBits.getByte_word_reverse` and `PageContent.toPackedLE_toFixedBits` laws record the boundary. `PackedBytes.ofBits?` keeps partial bit lengths explicit by accepting only widths divisible by eight. The alignment theorem records the exact `width = byteLength * 8` equality, the `BitVec.cast` payload equality, and the `toNat` roundtrip.

## What survives from held reference #7541

The reusable part is the raw codec shape. The held branch's shift and mask operations, little-endian byte order, exact-length list conversion, and division/bitwise proof strategy remain applicable when a later implementation needs a kernel-oriented codec. Those ideas are restated here against native `BitVec` operations and the current `Span.Relative` seam.

The laws that need restating for this representation are the native payload laws. They include wrapping modulo `2 ^ width`, checked construction succeeding exactly below that bound, `BitVec.cast` preserving `toNat`, little-endian join order, byte lookup and slice bounds, byte alignment, leading-zero preservation, and exact list/array lengths. The new tests exercise width zero, high-bit rejection versus wrapping, nonuniform bytes, cross-byte slices, empty spans at the end, and byte-to-bit divisibility.

The representative held definitions and callers are `Silmaril/Prelude/PackedBytes/Defs.lean`, `Silmaril/Prelude/PackedBytes/Thms.lean`, `Silmaril/Prelude/PackedBytes/Tests.lean`, `Silmaril/Prelude/NBytes/Defs.lean`, `Silmaril/Prelude/NBytes/Binary/Defs.lean`, and `Silmaril/Prelude/Span/NBytes/Defs.lean` in [#7541](https://github.com/hiloopai/silmaril-lean/pull/7541). Its proof dependence runs through `Silmaril/Proofs/Prelude/PackedBytes/Basic.lean`, `Silmaril/Proofs/Prelude/NBytes/Basic.lean`, `Silmaril/Proofs/Prelude/NBytes/Binary.lean`, and `Silmaril/Proofs/Prelude/NBytes/Equiv.lean`. Those modules are reference material only in this change.

The parallel migration risk is an accidental dual API. Existing NBytes payload callers have byte-count caches, malformed-cache cases, and span adapters whose assumptions must be restated at their own seams. A later migration should preserve each caller's byte-unit invariant and move one reviewed seam at a time. Tagged segment code and the separate work in [#7549](https://github.com/hiloopai/silmaril-lean/pull/7549) are outside this foundation.

## Verification

From the repository root, with the pinned toolchain in the development container:

```text
docker build --network host -f .devcontainer/Dockerfile --target development -t silmaril-dev .
docker run --rm --network host -u vscode -v "$PWD:/workspaces/silmaril" \
  -w /workspaces/silmaril silmaril-dev lake build --wfail \
  Silmaril.Prelude.ByteVec.Defs Silmaril.Prelude.ByteVec.Thms \
  Silmaril.Prelude.ByteVec.Tests
```

The current checked paths are the three `Silmaril/Prelude/ByteVec` modules, `Silmaril/Proofs/Prelude/ByteVec/Basic.lean`, and this note. The scoped change contains only these foundation files and its focused documentation.
