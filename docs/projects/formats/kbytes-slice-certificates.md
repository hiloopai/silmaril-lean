# Checked KBytes literal certificates

Import `Silmaril.Prelude.Bytes.Literal.Window.Elab` publicly in a producer using
`kbytes_literal`. For definitions and direct theorem proofs, the registry-free imports are
`Silmaril.Prelude.Bytes.Literal.Window.Defs` and `Silmaril.Prelude.Bytes.Literal.Window.Thms`.
The declarations live under `Silmaril.KBytes.Literal`.

```lean
namespace Demo
kbytes_def raw of_chunks 4 18 [0x04030201, 0x08070605, 0x0c0b0a09, 0x100f0e0d, 0x1211]
kbytes_literal bytes of_kbytes raw
  blocks [3, 4] windows [(4, 8), (7, 11)]
end Demo
```

`kbytes_def` produces the source and its proofs. The view command reads `raw.eq_ofChunks` for
the chunk width, logical size and chunk declaration. Its body points at `raw` and carries
`raw.wf_true`. It exports `Demo.bytes.len_eq` from `raw.len_eq` while keeping the view body
inside the producer. `kbytes_def` also supports file input subject to its documented build-input
tracking requirements. [Landed producer](../../../Silmaril/Prelude/Bytes/Elab/Defs.lean)

The view command emits `Demo.bytes_3`, `Demo.bytes_4`, `Demo.bytes_4_to_8` and `Demo.bytes_7_to_11`,
each with a checked `_eq` theorem. A consumer can use those names directly or resolve a certificate with
`byte_cert% Demo.bytes block 3` or `rw [byte_cert% Demo.bytes window 7 to 11]`. Rewrite uses Lean's
ordinary matching and propagates its errors. Registration adds no `simp` rules. See the two-module
[producer](../../../Silmaril/Data/KBytesLiteral/Producer.lean) and
[consumer](../../../Silmaril/Data/KBytesLiteral/Tests.lean).

## Coordinates and layout

Windows use checked, zero-based, half-open raw byte offsets `[start, stop)`. A reversed range or
an endpoint past the logical size returns `none`. An empty window at the end succeeds. Block
indices count fixed-width blocks. Their starts are `index * blockSize`, and the last block ends
at the logical byte size if it is short. Byte offsets, block or page indices, and decoded units
are distinct coordinates. For `[off, off + len)`, prove `off + len ≤ source.len` before using
`KBytes.slice` or a bounded read. `Literal.window?_of_slice` transports the numerical bound
through the source length equation. [Byte convention](../../conventions/bytes.md#42-bounds-and-checked-slicing-never-silently-clamp)

The literal's dense extent is `[0, bytes.len)`. A short final block carries exactly the remaining
logical bytes. The producer checks the chunk count and rejects packed values with digits past
their logical width. The extent includes no implicit block padding or holes. `Literal.ofKBytes?`
validates a positive block size and all cached lengths. A `Literal` carries those proofs, so each
selection checks its bounds and can use the caches directly. `Literal.window?_spec` gives the
selected bytes, their length and well-formedness.

The canonical `kbytes_def` source uses the landed left-balanced layout with binary fanout and
up to 64 levels of internal nodes. For a node starting at `start`, the child boundary is
`start + left.len`, and the right child ends at `start + node.len`. `Literal.window?` slices
that particular tree, and the generated `_eq` certificate identifies its exact named witness.
A cross-boundary window can retain a node, as `[7, 11)` does in the fixture. The same range in a
well-formed packed source with the same bytes can yield a leaf. Across source representations,
use `Literal.window?_equiv_slice`, where `≈` means equality of `toList`.
[Window API](../../../Silmaril/Prelude/Bytes/Literal/Window/Thms.lean)

The producer checks each witness against `raw`. The imported consumer first checks that `rfl`
fails with the view body hidden, then proves the aligned window with its certificate. This guards
against expanding the whole source during downstream proof elaboration. A local
`let win := raw.slice off len` can expose the landed `.abbrev` source to definitional equality
and exhaust `maxRecDepth`. The named window and its theorem give the consumer a small term to
use directly.

## Page-storage handoff

The proposed `PageLike P n` provides `Fin n`-indexed `get` and `set`. An adapter can use a checked
logical-byte window as input to a page after enforcing the format's width and alignment. The
proposed dense `PageColl.get?` uses zero-based page indices and is present exactly below the page
count. Its framing needs a logical length distinct from page capacity, with any zero padding in
the final page handled explicitly. These interfaces remain open.
[PageLike #6714](https://github.com/hiloopai/silmaril-lean/pull/6714) ·
[Adapter #6734](https://github.com/hiloopai/silmaril-lean/pull/6734) ·
[Dense PageColl #6720](https://github.com/hiloopai/silmaril-lean/pull/6720)

For a sparse page map, landed `SparseTree.Layout.lookup` distinguishes `pastEnd`, `vacant`, and
`occupied`, including an occupied zero value. `FilledLayout` supplies a default for vacancies.
[SparseTree layout #6716](https://github.com/hiloopai/silmaril-lean/pull/6716)

The open SQLite integration maps zero-based index `j` to page number `j + 1`, uses an explicit
page width from the file header, and requires full pages without frame tails or holes. Its
format adapter belongs downstream of the proposed page interfaces.
[SQLite #6727](https://github.com/hiloopai/silmaril-lean/pull/6727)

## Registration hook

`Silmaril.Prelude.SliceCert.Defs` exports two independent persistent indexes.
`SliceCert.LookupKey` carries the fully qualified root, a versioned `Profile`, a typed
`Path` and a segment or composition kind. `registerLookup key rhs theoremName` validates
both sides of a closed equation. `lookupProof key` returns the original theorem term, and
`composeLookup keys maxSteps` forms equality transitivity over adjoining composition edges
within one profile. Path normalization strips elaborator metadata and canonicalizes built-in
natural numerals, preserving the typed constructors supplied by the producer. An edge joins
only when its normalized right side is the next keyed left side.

`SliceCert.NamedKey` carries the root, typed path and address space.
`registerNamed key record` checks that the selection equation names the value declaration
directly or under the producer's constructors
and that its bounds theorem proves `BoundsHold start stop (extentOp root)`.
`lookupNamed key` returns the declaration, equation and bounds metadata. Both indexes reject
duplicate registrations and report missing or conflicting imports. KBytes registers every
selected block and window in both indexes using checked profile version 1 and logical byte
addresses. The selection commands leave all other keys absent.

### Import and registrar scope

A direct import of a registrar makes its entries available locally. Use `public import` along
a chain that should re-export the entries to downstream modules. A plain import through an
intermediate module limits the entries to that module. A diamond of public imports of the same
registrar carries its registrations once.

Designate one registrar module per key in each v1 index. Two modules that independently
register the same key cause a conflict when looked up together. The diagnostic repeats the
theorem name when both modules registered the same theorem and lists the distinct names when
they registered different theorems.

Registry diagnostics report the entries visible through the current module's imports. A consumer
with the theorem in scope can still use `exact Demo.bytes_7_to_11_eq` directly. The selection's
semantics come from its checked theorem or underlying operation.

The opt-in syntax in `Silmaril.Prelude.SliceCert.Elab` takes a profile name and version,
a kind, and the typed application. Importing a producer makes its entries available to
the following consumer proof. `lookup_chain%` accepts at most 32 explicit steps.

```lean
-- Producer
register_lookup sample_windowFromBlock_eq for
  (Silmaril.KBytes.Literal.checked @ 1 composition windowFromBlock sample 1 3 4) as
  sample.window? 7 11

-- Consumer
example : windowFromBlock sample 1 3 4 = some sample_7_to_11 :=
  lookup_chain% [Silmaril.KBytes.Literal.checked @ 1 composition windowFromBlock sample 1 3 4,
    Silmaril.KBytes.Literal.checked @ 1 segment sample.window? 7 11]
```

A producer that already emits named equations can call the same hook. For example, a future JSON
producer can supply its own operation and the canonical term of its own typed path, with index
and key arguments preserved by the path constructors. Each producer chooses its result type and
equation right side. The pilot supports closed, monomorphic equations with the root as the first
argument. Shared declarations for overlapping large selections are follow-up work. The measured
text benchmark informs the benchmark design for separating producer and consumer costs.
[Benchmark design #6700](https://github.com/hiloopai/silmaril-lean/pull/6700)

A future derived-claim index can use a separate key with root, profile, a claim name and typed
parameters. It would validate the theorem against an explicit proposition schema. Claim storage
and elaboration are deferred.

```sh
lake build --wfail +Silmaril.Data.KBytesLiteral.Tests
```

The target is included in the library's Lean CI through the `Silmaril.Data.+` glob.
