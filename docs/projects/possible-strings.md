# Possible strings: set-valued indexed observations

This guide documents the landed `Silmaril.PossibleString` core (`#7475`) and
explains how it fits alongside Silmaril's existing fixed-width stream, byte,
page, and sparse disk APIs.

**Scope boundary.** Sections 1–5 describe declarations shipped on `main`
(`Silmaril.Prelude.PossibleString.Basic` and
`Silmaril.Prelude.PossibleString.Window`, plus existing neighbor modules in
`Silmaril.Streams`, `Silmaril.KBytes`, and `Silmaril.Machine.HDD`). Section 6
records planned terminology and design boundaries for follow-on slices; no Lean
declarations or representations are invented there for types that have not yet
landed.

## 1. Shipped modules and imports

The landed core lives in the `Prelude` region under namespace
`Silmaril.PossibleString`:

| Import | Contents |
| --- | --- |
| `Silmaril.Prelude.PossibleString.Basic` | Stable public import re-exporting `Defs` and `Thms` for `Point`, support/determinism/finiteness predicates, pointwise combinators, `stride`, `empty`, `singleton`, `pointInf`, and `pointSup`. |
| `Silmaril.Prelude.PossibleString.Window` | Stable public import re-exporting `Window.Defs` and `Window.Thms` for `Window`, `StridedWindow`, `strideWindow`, `pointWindow`, `Observes`, `StridedObserves`, `observe`, `marginal`, `saturate`, `Consistent`, and `saturatedJoin`. |

See also [Fixed-width streams and compressed pages](fixed-streams.md) for the
existing `Silmaril.Streams.FixedBits` and `Silmaril.Streams.PageContent` APIs
discussed in Section 5.

## 2. Points, sets, and holes versus stored zero

A point assigns a **set of possible values** to every natural coordinate:

- `Point (α : Type u) := Nat → Set α`
- `WidthPoint (α : Type u) := Nat → Nat → Set α`
- `BitPoint := Point KBits.Bit` (`KBits.Bit` is an `abbrev` for `Bool`)
- `BytePoint := Point UInt8`
- `WordPoint (width : Nat) := Point (BitVec width)`

A crucial distinction throughout `PossibleString` is between an **absent
coordinate (a hole)**, a **stored zero**, a **multiple-candidate cell**, and an
**unrestricted cell**:

| State at coordinate `i` (`BytePoint`) | Value of `p i` | `i ∈ support p`? | Deterministic at `i`? | Meaning |
| --- | --- | --- | --- | --- |
| Hole / absent | `∅` | No | Yes (vacuously) | No value is observed at `i`. |
| Stored zero | `{0}` | Yes | Yes | Coordinate `i` is present and definitely holds byte `0x00`. |
| Two candidates | `{0x10, 0x20}` | Yes | No | Coordinate `i` is present and may be `0x10` or `0x20`. |
| Unrestricted (`all`) | `Set.univ` | Yes | No | Coordinate `i` may hold any `UInt8` value (`0x00`..`0xFF`). |

Because `support p` is `{i | (p i).Nonempty}` (`mem_support`), a hole `∅` is
never equal to `{0}` (or `{false}` for `BitPoint`). In particular:

- `empty` maps every coordinate to `∅` (`empty_apply`), so its support is empty.
- `singleton i x` maps coordinate `i` to `{x}` and every `j ≠ i` to `∅`
  (`singleton_mem`, `singleton_le_iff`).
- `Deterministic p` is `∀ i, (p i).Subsingleton`: every coordinate has at most
  one possible value, so holes (`∅`) are allowed alongside singletons (`{x}`).
- `FiniteSupport p` is `(support p).Finite` (`finiteSupport_iff`).

### Pointwise combinators and order

Because `Point α` is an `abbrev` for `Nat → Set α`, its order `p ≤ q` is
pointwise inclusion (`∀ i, p i ⊆ q i`). The core also ships explicit operations
and monotonicity theorems:

| Declaration | Module | Summary |
| --- | --- | --- |
| `support`, `mem_support` | `PossibleString.Basic` | `i ∈ support p ↔ (p i).Nonempty` |
| `Deterministic` | `PossibleString.Defs` | `∀ i, (p i).Subsingleton` |
| `FiniteSupport`, `finiteSupport_iff` | `PossibleString.Basic` | `(support p).Finite` |
| `map`, `map_mono` | `PossibleString.Basic` | Coordinatewise image `fun i => f '' p i` |
| `product`, `product_mono` | `PossibleString.Basic` | Coordinatewise `Set.prod (p i) (q i)` |
| `productMap`, `productMap_mono` | `PossibleString.Basic` | Coordinatewise `map` over `product` |
| `stride` | `PossibleString.Defs` | `fun i => p (start + step * i)` |
| `empty`, `empty_apply` | `PossibleString.Basic` | Everywhere `∅` |
| `singleton`, `singleton_mem`, `singleton_le_iff` | `PossibleString.Basic` | Single coordinate `{x}`, `∅` elsewhere; `singleton i x ≤ p ↔ x ∈ p i` |
| `pointInf`, `pointInf_apply` | `PossibleString.Basic` | Pointwise intersection `p i ∩ q i` |
| `pointSup`, `pointSup_apply` | `PossibleString.Basic` | Pointwise union `p i ∪ q i` |

## 3. Independent cells and no cross-coordinate correlations

`Point α` and `Window α` intentionally model **coordinatewise independent**
possible values, not arbitrary subsets of whole memories `Set (Nat → α)`.

### Worked example: the `00` / `11` closure

Suppose a 2-bit system can only be in two correlated global states:

- state `A`: bit 0 is `0`, bit 1 is `0` (`00`)
- state `B`: bit 0 is `1`, bit 1 is `1` (`11`)

In a globally correlated model (`Set (Fin 2 → Bool)`), the set `{00, 11}`
remembers that bit 0 and bit 1 must be equal.

Now project `{00, 11}` into `PossibleString` by taking coordinatewise
marginals:

- at coordinate `0`: `{0, 1}`
- at coordinate `1`: `{0, 1}`

When you inspect the windows observed by that point (or saturate `{w_00, w_11}`
with `saturate`), coordinate `0` and coordinate `1` vary **independently**. The
independent product `{0, 1} × {0, 1}` admits all four 2-bit strings:

```text
Correlated set:    { 00, 11 }
Coordinate sets:   coord 0 ↦ {0, 1},  coord 1 ↦ {0, 1}
Saturated closure: { 00, 01, 10, 11 }   (01 and 10 are added)
```

This is a feature, not a bug: dropping cross-coordinate correlations makes the
point/window adjunction (`marginal_le_iff`) exact and keeps point operations
purely local. The tradeoff is equally clear: `PossibleString` **cannot**
directly encode relational invariants linking distinct coordinates (such as
"bit 0 equals bit 1", parity bits, or checksums) inside a single `Point` or
`Window`.

### Holes inside a window and candidate-tuple collapse

A `Window α` stores `values : Fin length → Set α`. Keep two distinct readings
straight:

1. **Pointwise observation (`Observes p w`)** is `∀ j, w.values j ⊆ p (w.coord j)`.
   If a slot has `w.values j = ∅`, then `∅ ⊆ p (w.coord j)` holds regardless of
   what `p` holds at `w.coord j`. An empty slot imposes no constraint on `p` and
   contributes nothing to `marginal`.
2. **Whole-tuple candidates** (choosing a tuple `xs : Fin w.length → α` with
   `∀ j, xs j ∈ w.values j`) form the `Fin`-indexed dependent product of
   `w.values`. If **even one** slot `j` is a hole (`w.values j = ∅`), there are
   no complete tuples at all — the entire product is empty. Consequently,
   knowing that two windows have the same (empty) set of whole-tuple candidates
   does **not** recover the non-empty value sets at their other coordinates.

## 4. Windows, strided sampling, and saturation

### Contiguous windows

`Window α` (in `Silmaril.Prelude.PossibleString.Window.Defs`) records:

- `start : Nat` — first logical coordinate
- `length : Nat` — number of coordinates, possibly `0`
- `values : Fin length → Set α` — independent value set per tuple coordinate

Coordinate `j : Fin w.length` refers to `w.coord j = w.start + j.1`, covering
the half-open interval `[w.start, w.start + w.length)`.

Key constructors and rules:

- **Empty window (`emptyWindow start`)**: has `length = 0` and
  `values = Fin.elim0`. It **preserves `start`** (so `emptyWindow 0` and
  `emptyWindow 5` are distinct `Window` values), while every `Fin 0`-quantified
  condition is vacuous. In particular, `Observes p (emptyWindow start)` holds
  for every `p`, including `empty`.
- **Singleton window (`singletonWindow i x`)**: has `start = i`, `length = 1`,
  and constant value `{x}`. By `singleton_observes_iff`,
  `singletonWindow i x ∈ observe p ↔ x ∈ p i`.
- **Contiguous sampling (`pointWindow p start length`)**: samples
  `fun j => p (start + j.1)` at `[start, start + length)`.

### Strided source versus contiguous output

`StridedWindow α` is a separate structure with four fields: `start`, `stride`,
`length`, and `values : Fin length → Set α`. It separates **where values are
read** from **their contiguous output view**:

- **Source coordinate**: `w.sourceCoord j = w.start + w.stride * j.1`
  (`strideWindow_source_coord`).
- **Source sampling**: `strideWindow p start stride length` populates slot `j`
  with `p (start + stride * j.1)` and always satisfies
  `StridedObserves p (strideWindow p start stride length)`
  (`strideWindow_source_observes`).
- **Contiguous output view**: `w.toWindow` returns `⟨w.start, w.length, w.values⟩`,
  whose `Window.coord j` is `w.start + j.1` (stride dropped, output slots
  contiguous starting at `w.start`).

Edge cases and traps to watch:

- **Unit stride (`stride = 1`)**: `(strideWindow p start 1 length).toWindow =
  pointWindow p start length` (`strideWindow_step_one`).
- **Stride > 1**: `strideWindow_distinct_cells` illustrates sampling `start = 2`,
  `stride = 2`, `length = 2` from a point with `{10}` at `2` and `{20}` at `4`,
  giving slot `0 ↦ {10}` and slot `1 ↦ {20}`. Note that when `w.stride ≠ 1` and
  `w.length ≥ 2`, `StridedObserves p w` does **not** imply `Observes p w.toWindow`:
  `w` reads coordinates `start + stride * j`, while `w.toWindow` interprets
  those values at contiguous coordinates `start + j`. Likewise,
  `stride p start step` reindexes source coordinates to `0, 1, 2, …`, whereas
  `StridedWindow.toWindow` keeps `start := w.start`.
- **Zero stride (`stride = 0`)**: every slot reads the same source coordinate
  `start`, yet each output slot still carries its own independent choice set
  (`strideWindow_zero_stride`: sampling `{10, 20}` at coordinate `3` with
  `stride = 0`, `length = 2` puts `{10, 20}` in both slot `0` and slot `1`, so
  candidate pairs include `(10, 20)` and `(20, 10)`, not just `(10, 10)` and
  `(20, 20)`).
- **Zero length (`length = 0`)**: `(strideWindow p start stride 0).length = 0`
  and `(strideWindow p start stride 0).toWindow = emptyWindow start`
  (`strideWindow_empty_length`), regardless of `stride`.

### Pointwise lattice versus saturated joins

On `Point α`, meets and joins are pointwise (`pointInf`, `pointSup`). On window
families `Set (Window α)`, `marginal` and `observe` form a Galois connection:

```text
marginal ws ≤ p   ↔   ws ⊆ observe p          (marginal_le_iff)
marginal (observe p) = p                      (marginal_observe)
```

Defining `saturate ws := observe (marginal ws)` gives a closure operator on
`Set (Window α)` whose fixed points are the consistent families
(`Consistent ws ↔ saturate ws = ws`, `consistent_iff_fixed`):

- Extensive: `ws ⊆ saturate ws` (`subset_saturate`, `saturate_extensive`)
- Monotone: `s ⊆ t → saturate s ⊆ saturate t` (`saturate_mono`)
- Idempotent: `saturate (saturate ws) = saturate ws` (`saturate_idem`,
  `consistent_saturate`)
- Least closed upper bound: `s ⊆ t → Consistent t → saturate s ⊆ t`
  (`saturate_le_of_subset_consistent`)

**Meets versus joins of consistent families:**

- **Meet is ordinary intersection** (`consistent_inter`): if `Consistent s` and
  `Consistent t`, then `Consistent (s ∩ t)`.
- **Join is NOT ordinary union**: the union `s ∪ t` of two consistent families
  generally fails to be consistent. For example, let `s = observe (singleton 0 0)`
  and `t = observe (singleton 0 1)` (or `s = observe` of `00` and `t = observe`
  of `11`). A window with `{0, 1}` at coordinate `0` (or the cross-term window
  `01`) belongs to neither `s` nor `t`, so it is missing from `s ∪ t`, yet it is
  admitted by `marginal (s ∪ t)`.
- **Saturated join (`saturatedJoin s t := saturate (s ∪ t)`)** restores
  consistency and is the least consistent upper bound of `s` and `t`
  (`consistent_saturatedJoin`, `subset_saturatedJoin_left`,
  `subset_saturatedJoin_right`, `saturatedJoin_least`).

Also note that `observe empty` is **not** `∅`: it contains every `emptyWindow start`
and every window whose slots are all `∅`. Thus `observe empty` is the bottom
consistent window family, while `∅ : Set (Window α)` is not consistent
(`saturate ∅ = observe empty`).

### Complete table of shipped `Window` theorems

| Declaration | Summary |
| --- | --- |
| `strideWindow_source_observes` | `StridedObserves p (strideWindow p start stride length)` |
| `strideWindow_step_one` | `(strideWindow p start 1 length).toWindow = pointWindow p start length` |
| `strideWindow_source_coord` | `(strideWindow p start stride length).sourceCoord j = start + stride * j.1` |
| `strideWindow_distinct_cells` | Worked example with `start = 2, stride = 2, length = 2` |
| `strideWindow_zero_stride` | Worked example with `start = 3, stride = 0, length = 2` |
| `strideWindow_empty_length` | Length `0` yields `emptyWindow start` |
| `observes_iff_mem_observe` | `Observes p w ↔ w ∈ observe p` |
| `marginal_mem` | `w ∈ ws → w.values j ⊆ marginal ws (w.coord j)` |
| `singleton_observes_iff` | `singletonWindow i x ∈ observe p ↔ x ∈ p i` |
| `marginal_observe` | `marginal (observe p) = p` |
| `marginal_mono`, `observe_mono` | Order preservation of `marginal` and `observe` |
| `marginal_le_iff` | Galois adjunction `marginal ws ≤ p ↔ ws ⊆ observe p` |
| `subset_saturate`, `saturate_extensive` | `ws ⊆ saturate ws` |
| `saturate_mono`, `saturate_idem` | Closure monotonicity and idempotence |
| `saturate_le_of_subset_consistent` | `s ⊆ t → Consistent t → saturate s ⊆ t` |
| `consistent_saturate`, `consistent_iff_fixed` | Fixed-point characterization of `Consistent` |
| `consistent_inter` | Closure of `Consistent` under `∩` |
| `saturatedJoin`, `consistent_saturatedJoin` | `saturate (s ∪ t)` is consistent |
| `subset_saturatedJoin_left`, `subset_saturatedJoin_right`, `saturatedJoin_least` | Least upper bound laws for `saturatedJoin` |

## 5. Byte order, packing limits, and shipped byte/stream/page/HDD neighbors

The landed `#7475` slice defines `BitPoint`, `BytePoint`, `WordPoint`, and
`WidthPoint`, while packing/endian and stream/page/HDD bridges for
`PossibleString` remain follow-on slices. When designing or reading bridges
between `PossibleString` and Silmaril's shipped byte representations, two
contracts are critical: **explicit byte order** and **actual support versus EOF
zero padding**.

### Explicit byte order: whole word versus little-endian byte lanes

Silmaril's shipped fixed-width stream module
(`Silmaril.Prelude.Stream.Fixed.Defs` / `Thms`, documented in
[docs/projects/fixed-streams.md](fixed-streams.md)) fixes both bit and byte
order conventions explicitly:

- `FixedBits.bitVecEquiv width` and `FixedBits.packedWordEquiv width` read the
  whole stream as one **MSB-first** word (offset 0 is the most significant bit).
- `FixedBits.packedLEEquiv bytes` reads `8 * bytes` bits as a
  `PackedNat (8 * bytes)` whose **low lane holds byte 0** while **each byte
  remains MSB-first internally** (`FixedBits.getByte_toPackedLE`,
  `FixedBits.get_ofPackedLE`, `FixedBits.toListLE_toPackedLE`,
  `FixedBits.toBytes_toByteAligned_ofPackedLE`).
- `FixedBits.getByte_word_reverse` relates the two views: switching between the
  whole-word view and the little-endian byte-lane view reverses the byte index
  (`bytes - 1 - i` ↔ `i`) while preserving bit order inside each octet.

Concrete 4-byte example (`A3 9C 20 E7` in stream offset order `0, 1, 2, 3`):

| Interpretation | Landed equivalence | Numeric value |
| --- | --- | --- |
| Whole 32-bit MSB-first word | `FixedBits.bitVecEquiv 32` / `FixedBits.packedWordEquiv 32` | `0xA39C20E7` |
| Little-endian byte lanes (byte 0 = `0xA3` in low lane, MSB-first per byte) | `FixedBits.packedLEEquiv 4` | `0xE7209CA3` |

### Packing limits for set-valued observations

When lifting byte-level `PossibleString` values to packed words (or back):

1. **Byte order must be stated explicitly**: the same 4 bytes `A3 9C 20 E7`
   correspond to `0xA39C20E7` as a big-endian / whole word and `0xE7209CA3` as
   little-endian byte lanes.
2. **Round-trip losslessness holds for deterministic, hole-free spans**: a
   contiguous `k`-byte deterministic window with no `∅` slots packs injectively
   into a single `BitVec (8 * k)` or `PackedNat (8 * k)` under a chosen byte
   order.
3. **Non-deterministic packing versus marginalizing**: packing a window of byte
   sets produces a set of candidate words (their Cartesian product), whereas
   marginalizing a general set of candidate words back to per-byte sets loses
   cross-byte correlations (just as in Section 3's `00`/`11` example).
4. **Holes cannot be packed by zero-filling**: if any byte in a `k`-byte span
   is `∅`, no complete `k`-byte word is observed; substituting `0x00` would
   silently turn an absent coordinate into a stored zero.

### Actual support versus EOF zero padding in shipped neighbors

Existing Silmaril byte, stream, page, and disk representations are
**value-only** (no address translation, virtual-memory mappings, or
permissions), and several of them extend finite contents with **zeros past
EOF**. Bridges to `PossibleString` must respect logical extents and never infer
stored `{0}` values from out-of-bounds zero padding:

| Shipped representation | Checked APIs on `main` | Extent / EOF behavior | Bridge rule for `PossibleString` |
| --- | --- | --- | --- |
| `Silmaril.KBytes` | `KBytes.toByteArray`, `KBytes.sliceSpan?_eq_some_iff`, `KBytes.sliceSpan?_spec`, `KBytes.readSpanLE?_eq` | Exact logical length `source.len`; span slicing/reading succeeds iff `span.Fits source.len` (no overread). | Present coordinates are strictly `[0, source.len)`; coordinates `≥ source.len` are absent (`∅`). |
| `Silmaril.Streams.ByteAligned` | `ByteAligned.ofBytes`, `ByteAligned.toBytes`, `ByteAligned.listEquiv` | Subtype of `FiniteValid` with `bitLength = 8 * byteLength` and `HasZeroTail` (false/zero bits at and past EOF; zeros *before* EOF are data). | Present byte support is `[0, byteLength)`; `HasZeroTail` zeros past EOF must map to `∅`, not `{0}`. |
| `Silmaril.Streams.PageContent h` | `PageContent.toByteStream`, `PageContent.toFixedBits`, `PageContent.get_toByteStream`, `PageContent.get_toByteStream_of_ge`, `PageContent.toPackedLE_toFixedBits`, `PageContent.fixedBitsEquiv`, `PageContent.page4KEquiv` | Value-only extensional quotient of `2 ^ h` bytes; `toByteStream` returns `0` for `i ≥ 2 ^ h` (`get_toByteStream_of_ge`). | Present byte support is `[0, 2 ^ h)`; out-of-range zeros from `toByteStream` are padding, not stored `{0}`. |
| `Silmaril.Machine.HDD.File pageLog` | `File.toList`, `File.toByteStream`, `File.toByteAligned`, `File.readRange`, `File.readRange_eof`, `File.readPadded`, `File.readByte`, `File.readByte_eof`, `File.readAligned`, `File.toBytes_readAligned`, `File.toBytes_toByteAligned` | Sparse value-only disk image with logical `byteLength`. `readRange` clips at EOF (`readRange_eof` returns `KBytes.empty`), whereas `readPadded`, `readByte` (`readByte_eof`), `toByteStream`, and `readAligned` supply `0` past EOF. | Present byte support is `[0, byteLength)`. Use clipped logical extents (`readRange` / `byteLength`), never padded tail zeros from `readPadded` or `readAligned`, to determine membership. |

## 6. Planned terminology and design boundaries (not yet landed)

Follow-on slices build on `#7475` toward a fuller memory and bridge layer. The
terms below describe **planned design vocabulary and boundaries**, not landed
Lean declarations:

- **Value-only memory naming**:
  - Unrestricted deterministic **Memory** and set-valued **PossibleMemory**,
    both remaining strictly value-only (no address translation, page-table
    mappings, or permissions).
  - Opt-in **FiniteMemory** and **BoundedMemory** refinements when finiteness
    or an explicit upper bound is needed, keeping **actual support** (which
    coordinates are present) distinct from **EOF / capacity bounds**.
- **Footprints, maximal runs, sparse packed trees, and scoped predicates**:
  - Interval footprints and canonical maximal runs describing where a sparse
    memory is defined, paired with sparse packed tree storage.
  - Scoped deterministic, top, and total predicates relative to a footprint
    rather than globally over all of `Nat`.
- **Overlap compatibility (`AgreeOn`), deterministic partial unions, and covers**:
  - Overlap compatibility on shared coordinates (`AgreeOn`) is weaker than
    equality of sets: two partial observations with different supports can agree
    wherever both are defined without being equal, and non-deterministic
    observations can share candidates without having identical candidate sets.
  - Deterministic partial unions distinguish **disjoint** unions from
    **overlap-compatible** unions.
  - Choosing a representation: use **streams** for total/zero-tailed sequences
    with EOF, **deterministic segments** for exact offset-preserving spans on
    `[offset, offset + length)` (preserving `offset` even when `length = 0`),
    and **covers / sparse memories** when combining multiple partial regions.
- **Deterministic retraction, sparse read/write/copy, and frame laws**:
  - Retracting singleton-valued points/windows back to deterministic values.
  - Sparse read, write, and copy operations with frame theorems guaranteeing
    that coordinates outside the written footprint are unchanged.
- **Coherent views, executable observations, and canonical bridges**:
  - Coherent point, window, packed, and strided views with optional lawful
    executable observations proved faithful to the set-valued specification.
  - Bridges extending shipped bounded, finite-stream, `PageContent`, and
    `HDD.File` views into canonical value-only Memory / PossibleString views
    without overreading past logical extents or fabricating `{0}` from EOF
    padding.

## 7. Verification and current limitations

The landed `#7475` modules are checked in Lean with:

```sh
lake build --wfail +Silmaril.Prelude.PossibleString.Basic +Silmaril.Prelude.PossibleString.Defs +Silmaril.Prelude.PossibleString.Thms
lake build --wfail +Silmaril.Prelude.PossibleString.Window
scripts/check-layout.sh
```

Current boundaries of the landed `#7475` slice:

- **No cross-coordinate correlations**: `Point` and `Window` capture per-cell
  sets only; saturation closes under independent products.
- **No packing, endian, or stream/page/HDD bridges in `PossibleString` yet**:
  packing and stream/page/HDD bridges are separate slices; Section 5 documents
  the landed target APIs they must commute with.
- **No sparse update/copy/segment layer yet**: `PossibleString` currently ships
  read/observation and closure laws (`Point`, `Window`, `StridedWindow`,
  `observe`, `marginal`, `saturate`, `Consistent`, `saturatedJoin`).
- **Strided output re-anchoring**: `StridedWindow.toWindow` keeps `w.start`
  while discarding `w.stride`, so callers should use `StridedObserves` (not
  `Observes p w.toWindow`) when reasoning about source coordinates at
  `stride ≠ 1`.
