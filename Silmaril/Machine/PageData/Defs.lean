module

public import Mathlib.Data.Set.Basic

/-!
# Page values: exact byte content of fixed-size pages

A *page value* (`PageVal n`) is the complete byte content of a single page
of `n` bytes, modelled as a function from byte index (`Fin n`) to byte value
(`UInt8`).  A *page sequence* (`PageSeq n k`) is an ordered collection of `k`
such pages.  A *page set* (`PageSet n k`) is a predicate over sequences — an
exact description of which whole-collection states are possible.

## What this model contains

- Concrete byte content: each page is a function `Fin n → UInt8`.
- Ordered, indexed collections: pages are accessed by `Fin k`.
- Set-valued semantics: `PageSet` can capture exact or partial knowledge, and
  — crucially — can capture *correlation* between pages.

## What this model deliberately excludes

Virtual addresses, physical addresses, mappings, offsets, alignment,
non-overlap requirements, page-table or OS-level interactions.  Page identities
are abstract indices in `Fin k`; storage layout and address semantics are
separate concerns.

## Note on correlation

An independent (uncorrelated) `PageSet` is a product: choosing any value from
each page's projection independently yields a valid sequence.  A general
`PageSet` may impose cross-page constraints that cannot be captured per-page.
`Indep`, `indepClosure` and the theorems in `Thms` make this precise.
-/

@[expose] public section

namespace Silmaril.Machine.PageData

/-- The exact byte content of one page of `n` bytes. -/
abbrev PageVal (n : Nat) : Type := Fin n → UInt8

/-- An ordered collection of `k` page values, each of size `n`. -/
abbrev PageSeq (n k : Nat) : Type := Fin k → PageVal n

/-- A set of possible whole-collection values: the exact states a collection
of `k` pages of size `n` can be in. -/
abbrev PageSet (n k : Nat) : Type := Set (PageSeq n k)

variable {n k : Nat}

/-- The set of values that page `i` may carry across all sequences in `s`. -/
def proj (s : PageSet n k) (i : Fin k) : Set (PageVal n) :=
  {v | ∃ seq ∈ s, seq i = v}

/-- Replace page `i` in `seq` with `v`; every other page index is unchanged. -/
def update (seq : PageSeq n k) (i : Fin k) (v : PageVal n) : PageSeq n k :=
  fun j => if j = i then v else seq j

/-- A set is *independent* (uncorrelated) when every sequence whose per-page
value at each index is reachable in `s` belongs to `s` outright.  An
independent set imposes no constraint linking distinct pages. -/
def Indep (s : PageSet n k) : Prop :=
  ∀ seq, (∀ i, seq i ∈ proj s i) → seq ∈ s

/-- The independence closure of `s`: the smallest independent superset.
It accepts every sequence obtainable by choosing page values independently
from the per-page projections of `s`. -/
def indepClosure (s : PageSet n k) : PageSet n k :=
  {seq : PageSeq n k | ∀ i, seq i ∈ proj s i}

end Silmaril.Machine.PageData
