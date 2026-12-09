# Possible strings: set-valued indexed observations

This guide documents the landed `Silmaril.PossibleString` modules on `main`
(`#7475` point/window core, `#7477` half-open intervals, `#7480` canonical
maximal runs, and `#7481` partial byte observations) and explains how they fit
alongside Silmaril's existing fixed-width stream, byte, page, and sparse disk
APIs.

**Scope boundary.** Sections 1–6 describe declarations shipped on `main`
(`Silmaril.Prelude.PossibleString.{Basic,Window,Interval,Runs}` and
`Silmaril.Machine.Stream.PossibleString.{Defs,Thms,Examples}`, plus existing
neighbor modules in `Silmaril.Streams`, `Silmaril.KBytes`, and
`Silmaril.Machine.HDD`). Section 7 records planned terminology and design
boundaries for follow-on slices; no Lean declarations or representations are
invented there for types that have not yet landed.

## 1. Shipped modules and imports

The landed `PossibleString` modules span the `Prelude` and `Machine` regions
under namespace `Silmaril.PossibleString`:

| Import | Contents |
| --- | --- |
| `Silmaril.Prelude.PossibleString.Basic` | Stable public import re-exporting `Defs` and `Thms` for `Point`, support/determinism/finiteness predicates, pointwise combinators, `stride`, `empty`, `singleton`, `pointInf`, and `pointSup` (`#7475`). |
| `Silmaril.Prelude.PossibleString.Window` | Stable public import re-exporting `Window.Defs` and `Window.Thms` for `Window`, `StridedWindow`, `strideWindow`, `pointWindow`, `Observes`, `StridedObserves`, `observe`, `marginal`, `saturate`, `Consistent`, and `saturatedJoin` (`#7475`). |
| `Silmaril.Prelude.PossibleString.Interval` | Convenience import re-exporting `Interval.Defs` and `Interval.Thms` for half-open natural intervals `[lo, hi)`, `Nonempty`, `length`, `toSet`/`toFinset`, `Contains`, `splitAt`, `Adjacent`, `Separated`, and `Span.Absolute` bridges (`#7477`). |
| `Silmaril.Prelude.PossibleString.Runs` | Convenience import re-exporting `Runs.Defs` and `Runs.Thms` for canonical maximal run lists (`Covers`, `Canonical`, `ofFinset`, `add`, `normalize`, and uniqueness laws) (`#7480`). |
| `Silmaril.Machine.Stream.PossibleString.Thms` | Partial byte observations (`ByteObservation`, `toPoint`, direct finite-source adapters `ofList`/`ofByteArray`/`ofKBytes`/`ofByteStream`/`ofByteAligned`/`ofFixedBits`/`ofPage`/`ofFile`, `spanCandidate`, and commuting/EOF laws) (`#7481`). |

See also [Fixed-width streams and compressed pages](fixed-streams.md) for the
existing `Silmaril.Streams.FixedBits` and `Silmaril.Streams.PageContent` APIs
discussed in Section 6.

### Quick-start with shipped imports

The snippet below illustrates the exact shipped imports and core patterns
(adapted from the checked declarations in `Window/Thms.lean`,
`Interval/Tests.lean`, `Runs/Tests.lean`, and
`Machine/Stream/PossibleString/Examples.lean`; note that this combined
documentation snippet was not executed through `lean` locally in a bare
sandbox):

```lean
import Silmaril.Prelude.PossibleString.Basic
import Silmaril.Prelude.PossibleString.Window
import Silmaril.Prelude.PossibleString.Interval
import Silmaril.Prelude.PossibleString.Runs
import Silmaril.Machine.Stream.PossibleString.Thms

open Silmaril.PossibleString

-- 1. Point observations: stored zero vs hole (`#7475` + `#7481`)
#check (ByteObservation.ofList [0xA3, 0x00]).toPoint
#check ByteObservation.toPoint_eq_empty
#check ByteObservation.ofList_eq_none_iff

-- 2. Contiguous & strided windows, plus saturation (`#7475`)
#check pointWindow
#check strideWindow_source_observes
#check marginal_le_iff
#check consistent_saturatedJoin

-- 3. Half-open intervals and sparse canonical runs (`#7477` + `#7480`)
#check Interval.ofAbsolute
#check Runs.eq_ofFinset_iff
#check Runs.normalize_eq_normalize_iff
```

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

## 5. Half-open intervals and canonical maximal runs

Sparse supports and footprints are built on two landed geometry modules:
`Silmaril.Prelude.PossibleString.Interval` (`#7477`) and
`Silmaril.Prelude.PossibleString.Runs` (`#7480`).

### Half-open intervals (`Silmaril.PossibleString.Interval`)

`Interval` is a pair of natural endpoints `lo` and `hi` denoting `[lo, hi)`:

- **Endpoints are data, not just point sets**: `⟨3, 3⟩` and `⟨7, 7⟩` are
  distinct empty intervals, and reversed endpoints (`hi < lo`) are permitted
  and denote no points (`nonempty_iff : i.Nonempty ↔ i.lo < i.hi`,
  `toSet_eq_empty_iff`, `toFinset_eq_empty`).
- **Membership without enumeration**: `x ∈ i` checks `i.lo ≤ x ∧ x < i.hi`
  (`mem_iff`, `mem_mk`), and `i.toSet` (`mem_toSet`, `toSet_eq_Ico`) avoids
  enumerating elements. `i.toFinset` (`mem_toFinset`, `coe_toFinset`,
  `card_toFinset : i.toFinset.card = i.length`) enumerates `i.length = i.hi - i.lo`
  points.
- **Structural relations vs point sets**:
  - `outer.Contains inner` checks endpoint bounds `outer.lo ≤ inner.lo ∧ inner.hi ≤ outer.hi`
    (`contains_refl`, `contains_trans`, `mem_of_contains`,
    `toSet_subset_of_contains`). This is stricter than point inclusion when
    `inner` is empty or reversed (e.g., `⟨0, 3⟩` does not structurally contain
    `⟨5, 5⟩`), and agrees with point inclusion when `inner.Nonempty`
    (`contains_iff_toSet_subset`, `contains_iff_toFinset_subset`).
  - `i.splitAt cut` splits `[lo, hi)` into `(⟨lo, cut⟩, ⟨cut, hi⟩)`, covering
    `i` when `i.lo ≤ cut ∧ cut ≤ i.hi` (`splitAt_mem_iff`,
    `splitAt_fst_union_snd`).
  - `Adjacent` (`left.hi = right.lo ∨ right.hi = left.lo`) and `Separated`
    (`left.hi < right.lo ∨ right.hi < left.lo`) are symmetric (`Adjacent.symm`,
    `Separated.symm`) and imply disjointness (`adjacent_disjoint`,
    `separated_disjoint`). Two ordered, non-reversed adjacent intervals cover
    their joined interval (`adjacent_union`, `adjacent_union_rev`).
- **Bridge to `Silmaril.Span.Absolute`**: `Interval.ofAbsolute span` maps a
  span `[start, start + length)` to `⟨span.start, span.stop⟩` (`mem_ofAbsolute`,
  `length_ofAbsolute`, `contains_ofAbsolute_iff`). `Interval.toAbsolute? i`
  returns `some span` when `i.lo ≤ i.hi` and `none` iff `i.hi < i.lo`
  (`toAbsolute?_ofAbsolute`, `toAbsolute?_eq_none_iff`,
  `ofAbsolute_of_toAbsolute?_eq_some`).

### Canonical maximal runs (`Silmaril.PossibleString.Runs`)

A run list is a `List Interval` covering `Runs.Covers runs x`
(`∃ r ∈ runs, x ∈ r`, with `covers_nil`, `covers_cons`, `covers_append`,
`toSet`, `mem_toSet`, `toFinset`, `mem_toFinset`, `coe_toFinset`).

A run list is `Runs.Canonical` when every run is nonempty and every consecutive
pair has a **strict gap** (`r.hi < s.lo`, so at least one absent coordinate
separates adjacent runs):

- **Characterization**: `canonical_nil`, `canonical_cons_iff`,
  `Canonical.nonempty`, `Canonical.pairwise`, `Canonical.lo_le`, and
  `canonical_append_iff` (concatenating `rs ++ ss` is canonical iff both are
  canonical and every point of `rs` is at least two below every point of `ss`).
- **Uniqueness (`eq_of_covers_iff`)**: any two canonical run lists covering the
  same natural numbers are equal as lists.
- **From a finite set (`ofFinset`)**: `Runs.ofFinset s` sorts `s` and runs a
  single coalescing fold (`ofSorted` / `pushPoint`) touching only members of
  `s` — never enumerating gaps, so sparse high-address supports stay cheap.
  It is the unique canonical run list covering `s` (`canonical_ofFinset`,
  `covers_ofFinset`, `eq_ofFinset_iff`, `toFinset_ofFinset`,
  `ofFinset_toFinset`, `ofFinset_empty`).
- **Merging arbitrary interval families (`add`, `normalize`)**: `Runs.add i runs`
  inserts `i` while merging overlapping or touching runs (ignoring empty/reversed
  `i`), and `Runs.normalize` folds `add` over any `List Interval` without
  enumerating points (`covers_add`, `Canonical.add`, `canonical_normalize`,
  `covers_normalize`, `normalize_eq_self`, `normalize_eq_ofFinset`,
  `normalize_eq_normalize_iff`, `covers_append_adjacent`,
  `normalize_append_adjacent`).

#### Executable sparse example (from `Silmaril/Prelude/PossibleString/Runs/Tests.lean`)

The shipped test module exercises `ofFinset`, `normalize`, and `Covers` on
sparse high-address supports above `2 ^ 64` without enumerating the gaps:

```lean
module

import Silmaril.Prelude.PossibleString.Runs
meta import Silmaril.Prelude.PossibleString.Runs.Defs

open Silmaril.PossibleString Silmaril.PossibleString.Runs

-- Sparse high-address set: coalesces the three points without scanning gaps below 2^64.
#guard ofFinset {2 ^ 64 + 5, 2 ^ 64, 2 ^ 64 + 1} ==
    [⟨2 ^ 64, 2 ^ 64 + 2⟩, ⟨2 ^ 64 + 5, 2 ^ 64 + 6⟩]

-- Merging interval families and deciding membership without enumerating points.
example : normalize [⟨2 ^ 64, 2 ^ 65⟩, ⟨0, 1⟩] = [⟨0, 1⟩, ⟨2 ^ 64, 2 ^ 65⟩] := by decide
example : Covers [⟨0, 1⟩, ⟨2 ^ 64, 2 ^ 65⟩] (2 ^ 64 + 7) := by decide
```

Footprint wrapper types (`Footprint`, `Memory.footprint`) and sparse packed
trees are **not** yet on `main` and remain planned (Section 7).

## 6. Byte order, packing limits, and shipped partial byte-observation bridges

The landed slices connect `PossibleString` to Silmaril's byte, stream, page,
and disk APIs in two complementary ways:

- `#7477` bridges half-open `Interval` geometry with `Span.Absolute`
  (`Interval.ofAbsolute` / `Interval.toAbsolute?`).
- `#7481` (`Silmaril.Machine.Stream.PossibleString.Defs` / `Thms` / `Examples`)
  ships `ByteObservation := Nat → Option UInt8` — a deterministic partial byte
  reader with direct finite-source adapters and a lawful embedding
  `ByteObservation.toPoint : ByteObservation → BytePoint` (`none ↦ ∅`,
  `some b ↦ {b}`).

General endian-packing modules on `Point`/`Window` remain a follow-on slice.
Across all byte observations and bridges, two contracts are critical:
**explicit byte order** and **actual support versus EOF zero padding**.

### Shipped partial byte observations (`Silmaril.Machine.Stream.PossibleString.Thms`, `#7481`)

`Silmaril.PossibleString.ByteObservation` (`abbrev ByteObservation := Nat → Option UInt8`)
is a deterministic partial byte reader, **not** a memory store with writes or
ownership:

- **Generic `none` = absence (interior holes allowed)**: for an arbitrary
  `ByteObservation`, `none` means only that the offset is absent — an
  observation may have interior holes, present bytes after a hole, or
  infinitely many present offsets. (In `Examples.lean`, the holed observation
  with `1 ↦ none` and `2 ↦ some 0` is proved unequal to `ofList xs` for every
  `xs`.) A stored zero always reads `some 0`, never `none`.
- **Dense finite-source adapters (`none` = at or past logical end)**: every
  shipped finite-source adapter below is **dense** — every offset strictly
  below the source's logical end is `some b`, and `none` holds **if and only
  if** the offset is at or past that logical end (the `_eq_none_iff` laws).
- **No flattening or cost promise beyond what the underlying reads do**: each
  adapter delegates directly to its source's indexed or clipped read operation
  (`bytes[i]?` for `List`/`ByteArray`, `KBytes.get?`, `ByteStream.get`,
  `PageContent.read`, `(file.readRange i 1).get? 0`). The `ofList` equations
  are extensional specification theorems; callers should not assume any
  additional non-flattening or complexity guarantee beyond what those
  underlying read functions themselves perform.

Embedding into `BytePoint` (`Silmaril.PossibleString.ByteObservation.toPoint`):

- `toPoint (m : ByteObservation) : BytePoint` maps `some b ↦ {b}` and
  `none ↦ ∅`, satisfying `mem_toPoint`, `toPoint_eq_empty`,
  `deterministic_toPoint`, `support_toPoint`
  (`support m.toPoint = {i | (m i).isSome = true}`), and `toPoint_injective`.

Shipped finite-source adapters (all in `Silmaril.PossibleString.ByteObservation`,
verified against `origin/main` at `f75020caff`):

| Adapter (`ByteObservation.*`) | Underlying read | Logical end (`_eq_none_iff`) | Checked laws on `main` |
| --- | --- | --- | --- |
| `ofList` | `bytes[i]?` | `bytes.length ≤ i` | `ofList_apply`, `ofList_eq_none_iff`, `ofList_inj` |
| `ofByteArray` | `bytes[i]?` | `bytes.size ≤ i` | `ofByteArray_eq_ofList`, `ofByteArray_eq_none_iff`, `ofByteArray_toByteArray` |
| `ofKBytes` | `bytes.get?` | `bytes.len ≤ i` (no `wf` needed) | `ofKBytes_eq_ofList` (`wf`), `ofKBytes_eq_ofByteArray` (`wf`), `ofKBytes_eq_none_iff`, `ofKBytes_of_le` |
| `ofByteStream` | `if i < logicalLength then some (bytes.get i) else none` | `logicalLength ≤ i` | `ofByteStream_of_lt`, `ofByteStream_of_le`, `ofByteStream_eq_none_iff`, `ofByteStream_eq_some_zero_iff`, `ofByteStream_eq_ofList` |
| `ofByteAligned` | `ofByteStream bytes.val.bits.toBytes bytes.byteLength` | `bytes.byteLength ≤ i` | `ofByteAligned_eq_ofList`, `ofByteAligned_eq_none_iff`, `ofByteAligned_ofBytes` |
| `ofFixedBits` | `ofByteAligned bytes.toByteAligned` | `width ≤ i` | `ofFixedBits_eq_ofList`, `ofFixedBits_eq_none_iff`, `ofFixedBits_ofPackedLE` |
| `ofPage` | `if hi : i < 2 ^ h then some (page.read ⟨i, hi⟩) else none` | `2 ^ h ≤ i` | `ofPage_of_lt`, `ofPage_of_le`, `ofPage_eq_none_iff`, `ofPage_eq_ofByteStream`, `ofPage_eq_ofFixedBits`, `ofFixedBits_eq_ofPage`, `ofPage_eq_ofList`, `ofPage_ofPage`, `ofPage_inj` |
| `ofFile` | `(file.readRange i 1).get? 0` | `file.byteLength ≤ i` | `ofFile_eq_ofList`, `ofFile_eq_ofByteStream`, `ofFile_eq_ofByteAligned`, `ofFile_inj`, `byteLength_eq_of_ofFile_eq`, `ofFile_eq_none_iff`, `ofFile_eq_some_zero_iff` |

Key checked theorem signatures in `Silmaril.Machine.Stream.PossibleString.Thms`:

- `ByteObservation.ofKBytes_eq_ofByteArray {bytes : KBytes} (hwf : bytes.wf = true) : ofKBytes bytes = ofByteArray bytes.toByteArray`
- `ByteObservation.ofFile_eq_ofByteAligned {pageLog : Nat} (file : File pageLog) : ofFile file = ofByteAligned file.toByteAligned`
- `ByteObservation.ofFile_eq_none_iff {pageLog : Nat} (file : File pageLog) (i : Nat) : ofFile file i = none ↔ file.byteLength ≤ i`
- `ByteObservation.ofFile_inj {pageLog otherLog : Nat} {f : File pageLog} {g : File otherLog} : ofFile f = ofFile g ↔ f.toList = g.toList`
  (compares logical byte lists — values and logical length via
  `byteLength_eq_of_ofFile_eq` — **not** tree structure, page size, height,
  sparse zero subtrees, or physical bytes past EOF)
- `Silmaril.PossibleString.spanCandidate_iff_sliceSpan? {source : KBytes} (hwf : source.wf = true) {span : Span.Absolute} {candidate : List UInt8} : spanCandidate source span candidate ↔ ∃ result, source.sliceSpan? span = some result ∧ result.toList = candidate`

Kernel-checked examples (`Silmaril.Machine.Stream.PossibleString.Examples`)
verify `A3 9C 20 E7` against `0xE7209CA3` (packed LE) vs `0xA39C20E7` (whole
word), stored `some 0` vs EOF `none` on `KBytes`, `ByteAligned`, and
`HDD.File`, the interior-holed `ByteObservation` observed by no list, and two
differently structured `HDD.File` trees with equal `ofFile`.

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

Concrete 4-byte example (`A3 9C 20 E7` in stream offset order `0, 1, 2, 3`,
also checked in `Silmaril.Machine.Stream.PossibleString.Examples` via
`ByteObservation.ofFixedBits_ofPackedLE`):

| Interpretation | Landed equivalence | Numeric value |
| --- | --- | --- |
| Whole 32-bit MSB-first word | `FixedBits.bitVecEquiv 32` / `FixedBits.packedWordEquiv 32` | `0xA39C20E7` |
| Little-endian byte lanes (byte 0 = `0xA3` in low lane, MSB-first per byte) | `FixedBits.packedLEEquiv 4` | `0xE7209CA3` |

### Packing limits for set-valued observations

When lifting byte-level `PossibleString` values to packed words (or back):

1. **Byte order must be stated explicitly**: the same 4 bytes `A3 9C 20 E7`
   correspond to `0xA39C20E7` as a big-endian / whole word and `0xE7209CA3` as
   little-endian byte lanes.
2. **All nonempty independent lane sets are recoverable from complete product
   marginals**: deterministic, hole-free spans (each packing injectively to a
   single `BitVec (8 * k)` or `PackedNat (8 * k)`) are a **sufficient** special
   case, not a necessary restriction. More generally, for *any* tuple of
   **nonempty** independent lane sets `(S₀, …, S_{k-1})` (including
   nondeterministic ones), projecting the complete Cartesian product
   `S₀ × … × S_{k-1}` back to per-lane marginals recovers every `Sᵢ` verbatim.
3. **A hole destroys other-lane information (and cannot be zero-filled)**: if
   even one lane `Sⱼ` is `∅`, the complete Cartesian product is `∅` — no
   complete `k`-byte word exists, so projecting back cannot recover the
   nonempty sets in the remaining lanes. Substituting `0x00` for `∅` would
   silently conflate an absent coordinate with a stored zero.
4. **Arbitrary word sets can contain correlations**: starting from an arbitrary
   subset of packed words (e.g., `{0x0000, 0xFFFF}`) and taking per-byte
   marginals drops cross-byte correlations when re-forming the independent
   product (`{0x00, 0xFF} × {0x00, 0xFF}`, admitting `0x00FF` and `0xFF00`,
   just as in Section 3's `00`/`11` example).

### Actual support versus EOF zero padding in shipped neighbors

Existing Silmaril byte, stream, page, and disk representations are
**value-only** (no address translation, virtual-memory mappings, or
permissions), and several of them extend finite contents with **zeros past
EOF**. As enforced by `#7481`'s `_eq_none_iff` and `_eq_some_zero_iff` laws,
bridges must respect logical extents and never infer stored `{0}` values from
out-of-bounds zero padding:

| Shipped representation | Checked APIs on `main` | Extent / EOF behavior | `ByteObservation` bridge rule (`#7481`) |
| --- | --- | --- | --- |
| `Silmaril.KBytes` | `KBytes.toByteArray`, `KBytes.sliceSpan?_eq_some_iff`, `KBytes.sliceSpan?_spec`, `KBytes.readSpanLE?_eq` | Exact logical length `source.len`; span slicing/reading succeeds iff `span.Fits source.len` (no overread). | `ofKBytes` puts `none` iff `bytes.len ≤ i` (`ofKBytes_eq_none_iff`); `spanCandidate_iff_sliceSpan?` enforces `Fits`. |
| `Silmaril.Streams.ByteAligned` | `ByteAligned.ofBytes`, `ByteAligned.toBytes`, `ByteAligned.listEquiv` | Subtype of `FiniteValid` with `bitLength = 8 * byteLength` and `HasZeroTail` (false/zero bits at and past EOF; zeros *before* EOF are data). | `ofByteAligned` puts `none` iff `bytes.byteLength ≤ i` (`ofByteAligned_eq_none_iff`); `HasZeroTail` zeros past EOF map to `none` / `∅`, not `some 0` / `{0}`. |
| `Silmaril.Streams.PageContent h` | `PageContent.toByteStream`, `PageContent.toFixedBits`, `PageContent.get_toByteStream`, `PageContent.get_toByteStream_of_ge`, `PageContent.toPackedLE_toFixedBits`, `PageContent.fixedBitsEquiv`, `PageContent.page4KEquiv` | Value-only extensional quotient of `2 ^ h` bytes; `toByteStream` returns `0` for `i ≥ 2 ^ h` (`get_toByteStream_of_ge`). | `ofPage` puts `none` iff `2 ^ h ≤ i` (`ofPage_eq_none_iff`); out-of-range zeros from `toByteStream` are excluded (`ofPage_eq_ofByteStream`). |
| `Silmaril.Machine.HDD.File pageLog` | `File.toList`, `File.toByteStream`, `File.toByteAligned`, `File.readRange`, `File.readRange_eof`, `File.readPadded`, `File.readByte`, `File.readByte_eof`, `File.readAligned`, `File.toBytes_readAligned`, `File.toBytes_toByteAligned` | Sparse value-only disk image with logical `byteLength`. `readRange` clips at EOF (`readRange_eof` returns `KBytes.empty`), whereas `readPadded`, `readByte` (`readByte_eof`), `toByteStream`, and `readAligned` supply `0` past EOF. | `ofFile` reads via clipped `readRange` so `none` holds iff `file.byteLength ≤ i` (`ofFile_eq_none_iff`) and `some 0` holds only before EOF (`ofFile_eq_some_zero_iff`). |

## 7. Planned terminology and design boundaries (provisional)

Follow-on slices build on `#7475`, `#7477`, `#7480`, and `#7481` toward a
canonical byte memory layer. The items below — including canonical `Memory`
(`#7493`), footprint/point/window adapters (`#7489`, `#7491`), endian packing
on `Point`/`Window` (`#7484`), and region agreement (`#7485`) — are kept
**provisional** here until promoted into the shipped sections against merged
`main` declarations:

- **Canonical value-only byte memory naming (provisional `#7493`)**:
  - **Generic layer (shipped)**: retain generic
    `Silmaril.PossibleString.Point α` (and `BytePoint := Point UInt8`).
  - **`PossibleMemory`** (canonical set-valued byte memory): `Point UInt8` with
    independent product semantics (value-only: no address translation,
    page-table mappings, or permissions). Packed and strided laws also apply on
    `PossibleMemory`.
  - **`Memory`** (canonical deterministic partial byte memory): unrestricted
    deterministic partial byte memory using a **single representation**,
    preferring an extensional wrapper around `Nat → Option UInt8` (distinct
    from set-valued `PossibleMemory`, and not a provisional alias for
    `Point UInt8`).
  - **Executable embedding and deterministic equivalence**:
    - `Memory` embeds executably into `PossibleMemory` via `none ↦ ∅` and
      `some b ↦ {b}` (matching the pattern already shipped for
      `ByteObservation.toPoint` in `#7481`).
    - `Memory` is equivalent to `Deterministic` `PossibleMemory` points; the
      inverse retraction from a `Deterministic` `PossibleMemory` back to
      `Memory` is logical and **need not compute** from an arbitrary
      `Set UInt8`.
  - **Executable bridge pipeline**: executable bounded / logical-EOF
    observations (such as `#7481`'s `ByteArray`, `KBytes`, `ByteAligned`,
    `FixedBits`, `PageContent`, and `HDD.File` adapters) feed deterministic
    **`Memory` first** whenever the source is deterministic, and then compose
    with its lawful byte-set embedding into **`PossibleMemory`**.
  - **First-class actual `.footprint` on both `Memory` and `PossibleMemory`**:
    both `Memory` and `PossibleMemory` expose their **actual** present cells
    via `.footprint`, never a declared upper bound.
- **Opt-in `FiniteMemory` and `BoundedMemory` layers (and why default `Memory` is unrestricted)**:
  - **`BoundedMemory`** is a distinct opt-in layer carrying an exclusive upper
    bound **`endBound`** (every present address is `< endBound`). It explicitly
    **allows holes and trailing slack** below `endBound`, so `endBound` is
    neither the actual footprint nor a logical EOF.
  - **`FiniteMemory`** is a distinct opt-in layer for finite actual support. It
    supports a tight **`onePastLast`** bound defined as **`0` if the actual
    support is empty, else `max + 1`**. Note that `onePastLast` is **not**
    logical EOF: a dense 8-byte file ending in stored `0x00` has logical EOF
    `8` and `onePastLast = 8`, whereas a sparse memory with bytes at `{0, 2}`
    inside `endBound = 8` has `onePastLast = 3`, and an empty memory has
    `onePastLast = 0`.
  - **Why default `Memory` is unrestricted and tight bounds are not promised
    arbitrarily**:
    1. Unrestricted `Memory` supports sparse high addresses (e.g., above
       `2^64`), infinite or stream-backed states, and compositional partial
       memories without forcing every caller to carry or update capacity proofs.
    2. Computing a tight `onePastLast` (or even deciding emptiness or
       finiteness) cannot be promised executably for an arbitrary unrestricted
       `Nat → Option UInt8` (or arbitrary `Set UInt8`-valued `PossibleMemory`),
       because doing so would require inspecting infinitely many coordinates.
       Tight bounds therefore live on opt-in finite/bounded layers or finite
       representations (such as `Runs` or sparse packed trees), not as a
       general executable promise on unrestricted `Memory`.
- **Footprints, actual support versus declared bounds, and coverage vs touching (provisional `#7489` / `#7491` / `#7493`)**:
  - **Actual footprint (`Memory.footprint`) versus declared bound / EOF**:
    - A first-class **actual footprint** records only the addresses where a
      cell is actually present (`(p i).Nonempty`), excluding every hole (`∅`)
      and every out-of-bounds zero tail.
    - A **declared bound** (such as a capacity bound `[0, n)`, a window's
      declared span `[start, start + length)`, or a stream/file/page logical
      EOF) is an upper envelope on where cells *may* live, not a guarantee that
      every address inside it is present.
    - For example, a sparse memory bounded by `8` with bytes only at `{0, 2}`
      has declared bound `[0, 8)` (size 8) but actual footprint `{0, 2}` (size
      2); reading a window `[4, 8)` past the data has a nonempty declared range
      `[4, 8)` and an **empty** actual support.
    - For dense value-only bridges (finite byte streams, `PageContent h`, and
      `HDD.File`), the actual footprint tracks logical `byteLength` / `2 ^ h`
      strictly (`[0, byteLength)` or `[0, 2 ^ h)`): stored `0x00` bytes before
      EOF are in the actual footprint, while out-of-bounds zero padding from
      zero-tailed readers is never counted.
  - **Fully covered versus touches (and disjointness / tiling)**:
    When relating a read scope `R` to a write scope `W` (or a family of parts):

    | Relationship | Meaning | Frame effect on reading `R` after writing `W` |
    | --- | --- | --- |
    | **Disjoint** (`R ∩ W = ∅`) | No shared addresses. | Reading `R` is completely unchanged. |
    | **Touches** (`R ∩ W ≠ ∅`) | At least one shared address (partial overlap suffices). | Reading `R` *may* observe mixed old and new cells; neither pure-preservation nor full-replacement applies without splitting `R`. |
    | **Fully covered** (`R ⊆ W`, or `R ⊆ ⋃ᵢ Wᵢ`) | Every address of `R` lies inside `W` (or the union of the family). | A full overwrite on `W` determines every cell read from `R`. |
    | **Tiles** (`R = ⋃ᵢ Wᵢ`, pairwise disjoint) | Fully covers `R` with no overlap between parts. | Every address in `R` belongs to a unique part `Wᵢ`. |

    For example, on `R = [0, 4)`: `[2, 6)` **touches** `[0, 4)` (sharing
    `{2, 3}`) without covering it; `[0, 2)` and `[2, 4)` are pairwise disjoint
    and **tile** `[0, 4)`.
  - **Sparse packed trees and scoped predicates**:
    - Building on the landed `Interval` (`#7477`) and `Runs` (`#7480`) geometry
      to attach footprints to memories and sparse packed tree storage.
    - Scoped deterministic, top, and total predicates relative to a footprint
      rather than globally over all of `Nat`.
- **Update policy differences: scoped `overwrite` versus `patch` (provisional `#7489` / `#7491`)**:
  Two natural update policies behave identically on present source cells and
  **differ sharply at holes (`∅`)**:
  - **Scoped `overwrite` (on scope `S`)**: replaces *every* coordinate `i ∈ S`
    with the source cell — **holes included**. A hole in the source inside `S`
    **erases** the destination cell to `∅`; coordinates outside `S` are
    untouched.
  - **`patch` (no erasure of holes)**: writes *only* coordinates where the
    source is present (nonempty) and **preserves** the base cell wherever the
    source has a hole (`∅`).

  Concrete 4-byte example on `[0, 4)`:

  ```text
  index:                   0     1     2     3
  base:                  {A3}  {9C}  {20}  {E7}
  source:                {11}   ∅    {00}   ∅
  overwrite on [0, 3):   {11}   ∅    {00}  {E7}   (index 1 erased; index 3 outside scope)
  patch with source:     {11}  {9C}  {00}  {E7}   (index 1 preserved; stored {00} written at 2)
  ```

  Notice two consequences:
  1. Stored zero (`{00}` at index `2`) overwrites the base cell under **both**
     policies, whereas a hole (`∅` at index `1`) erases under `overwrite` and
     leaves the base cell intact under `patch`.
  2. A scoped `overwrite` on `S` is equivalent to erasing `S` from `base` and
     then patching `source` restricted to `S`; `overwrite` and `patch` coincide
     precisely when `S` equals the source's actual support (no holes inside
     `S`). Exact Lean theorem names will be added to the shipped sections once
     the footprint and bridge PRs compile and merge to `main`.
- **Region-scoped agreement and refinement relations (in-flight, draft `#7485`)**:
  When comparing two points `left` and `right` over a region `R ⊆ Nat` (such as
  a half-open range `[start, stop)`), five distinct relations separate
  *value-set inclusion*, *presence/hole matching*, *one-sided exactness*,
  *overlap compatibility*, and *full exact equality*:

  - Full **`AgreeOn`** compares **exact cell sets** at every address in scope
    (`left i = right i`), so **hole `∅` ≠ stored zero `{0}`**.
  - **`OverlapAgreesOn`** / compatibility concerns **shared support only**:
    exact cell-set equality (`left i = right i`) wherever *both* sides are
    nonempty, ignoring addresses where either side has a hole.
  - **Sharing some candidate (`(left i ∩ right i).Nonempty`) is neither exact
    agreement (`AgreeOn`) nor overlap equality (`OverlapAgreesOn`)**: for
    instance, `{0x9C}` and `{0x9C, 0x9D}` share candidate `0x9C`, yet their
    cell sets differ, so both `AgreeOn` and `OverlapAgreesOn` fail at that
    coordinate.

  | Planned relation | Condition on `i ∈ R` | Hole → present? | Compares holes? | Symmetric? |
  | --- | --- | --- | --- | --- |
  | `SubOn` | `left i ⊆ right i` | Yes (`∅ ⊆ {x}`) | No | No (directional) |
  | `SameDefinedOn` | `(left i).Nonempty ↔ (right i).Nonempty` | No | Yes (presence only) | Yes |
  | `OnDefinedLeft` | `(left i).Nonempty → left i = right i` | Yes (when `left i = ∅`) | No | No (directional) |
  | `OverlapAgreesOn` | `(left i).Nonempty → (right i).Nonempty → left i = right i` | Yes (both directions) | No | Yes |
  | `AgreeOn` | `left i = right i` | No | Yes (values & holes; `∅ ≠ {0}`) | Yes |

  **Two traps to avoid when choosing a relation:**
  1. **Equal declared footprints are not equal actual supports**: for bounded
     maps with holes, two maps may declare the same bounding interval (for
     example, `[0, 4)`) while one has a hole `∅` at byte `2` and the other
     stores `{0x00}` at byte `2`. Their declared footprints match, yet their
     actual restricted supports differ (`SameDefinedOn` and `AgreeOn` both
     fail).
  2. **Equal actual supports do not ensure equality for nondeterministic
     cells**: if `left 1 = {0x10}` and `right 1 = {0x10, 0x20}` on `[0, 4)`
     with matching presence elsewhere, `SameDefinedOn` (and even `SubOn`
     together with `SameDefinedOn`) holds while `AgreeOn`, `OnDefinedLeft`, and
     `OverlapAgreesOn` all fail.

  **Practical suggested choice of relations:**
  - Use **`SubOn`** when `right` is a sound over-approximation of `left`
    (allowing `left` to omit coordinates or have smaller candidate sets).
  - Combine **`SubOn` + `SameDefinedOn`** when `right` may widen candidate
    sets on defined cells without filling holes in `left`.
  - Use **`OnDefinedLeft`** when checking that a patch, segment, or smaller
    observation `left` is preserved *verbatim* inside a larger state `right`
    that may define additional coordinates.
  - Use **`OverlapAgreesOn`** as compatibility for partial unions / covers:
    no conflict wherever both sides are present, while either side may fill
    holes left by the other.
  - Use full **`AgreeOn`** when two observations must match identically on
    every coordinate in `R`, including exact hole placement.

  **Exercising half-open ranges `[start, stop)`:**
  Half-open ranges align with landed `Interval` (`[lo, hi)`, `#7477`):
  - **Empty and reversed ranges**: `[a, a)` (and `[b, a)` with `a < b`) contain
    no coordinates, so all five relations hold vacuously on `[a, a)`.
  - **Splitting and joining adjacent ranges**: for `start ≤ mid ≤ stop`,
    `[start, stop) = [start, mid) ∪ [mid, stop)` (matching
    `Interval.splitAt` / `Interval.adjacent_union`). Checking a relation on
    `[0, 4)` decomposes cleanly into `[0, 2)` and `[2, 4)`.
  - **Concrete 4-byte range `[0, 4)` with holes and nondeterminism**:
    consider three byte points restricted to `[0, 4)`:

    ```text
    index:    0       1            2       3
    p:       {A3}    {9C}          ∅      {E7}     (actual support {0, 1, 3})
    q:       {A3}    {9C}         {00}    {E7}     (actual support {0, 1, 2, 3})
    r:       {A3}    {9C, 9D}      ∅      {E7}     (actual support {0, 1, 3})
    ```

    - On **`[0, 2)`**: `p` and `q` satisfy all five relations (including
      `AgreeOn`); `p` and `r` satisfy `SubOn` and `SameDefinedOn`, but fail
      `OnDefinedLeft`, `OverlapAgreesOn`, and `AgreeOn` because of byte `1`.
    - On **`[2, 4)`**: `p` has a hole at `2` while `q` stores `{00}`. Thus
      `SubOn [2, 4) p q`, `OnDefinedLeft [2, 4) p q`, and
      `OverlapAgreesOn [2, 4) p q` hold, while `SameDefinedOn [2, 4) p q` and
      `AgreeOn [2, 4) p q` fail (and `SubOn [2, 4) q p` fails because `present
      → hole` is forbidden).
    - On the full range **`[0, 4)`**: `p` vs `q` satisfies `SubOn`,
      `OnDefinedLeft`, and `OverlapAgreesOn`, but not `SameDefinedOn` or
      `AgreeOn`; `p` vs `r` satisfies `SubOn` and `SameDefinedOn` (equal actual
      supports `{0, 1, 3}`), yet fails `OnDefinedLeft`, `OverlapAgreesOn`, and
      `AgreeOn` at the nondeterministic byte `1`; `q` vs `r` fails `SubOn` in
      both directions (hole vs `{00}` at `2`, `{9C}` vs `{9C, 9D}` at `1`),
      fails `SameDefinedOn`, and fails `OverlapAgreesOn` at `1`.

- **Deterministic partial unions, segments, and covers**:
  - Deterministic partial unions distinguish **disjoint** unions from
    **overlap-compatible** (`OverlapAgreesOn`) unions.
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

## 8. Verification and current limitations

The landed `PossibleString` modules (`#7475`, `#7477`, `#7480`, `#7481`) are
checked in Lean with:

```sh
lake build --wfail +Silmaril.Prelude.PossibleString.Basic +Silmaril.Prelude.PossibleString.Defs +Silmaril.Prelude.PossibleString.Thms
lake build --wfail +Silmaril.Prelude.PossibleString.Window
lake build --wfail +Silmaril.Prelude.PossibleString.Interval +Silmaril.Prelude.PossibleString.Interval.Tests
lake build --wfail +Silmaril.Prelude.PossibleString.Runs +Silmaril.Prelude.PossibleString.Runs.Tests
lake build --wfail +Silmaril.Machine.Stream.PossibleString.Thms +Silmaril.Machine.Stream.PossibleString.Examples
scripts/check-layout.sh
```

Current boundaries of the landed `PossibleString` slices:

- **No cross-coordinate correlations**: `Point` and `Window` capture per-cell
  sets only; saturation closes under independent products.
- **Partial byte observations landed; general endian packing (`#7484`) &
  canonical `Memory` wrapper (`#7493`) / adapters (`#7489`, `#7491`)
  provisional**: `#7481` ships deterministic `ByteObservation` adapters and
  `toPoint` for `ByteArray`, `KBytes`, `ByteStream`, `ByteAligned`,
  `FixedBits`, `PageContent`, and `HDD.File`, while general endian packing on
  `Point`/`Window` and the canonical `Memory`/`PossibleMemory`/`FiniteMemory`/
  `BoundedMemory` layers remain provisional in Section 7 until promoted.
- **No sparse update/copy/segment layer yet on `main`**: `PossibleString`
  currently ships read/observation and closure laws (`Point`, `Window`,
  `StridedWindow`, `observe`, `marginal`, `saturate`, `Consistent`,
  `saturatedJoin`), half-open interval geometry (`Interval`), canonical maximal
  runs (`Runs`), and partial byte observations (`ByteObservation`).
- **Strided output re-anchoring**: `StridedWindow.toWindow` keeps `w.start`
  while discarding `w.stride`, so callers should use `StridedObserves` (not
  `Observes p w.toWindow`) when reasoning about source coordinates at
  `stride ≠ 1`.
