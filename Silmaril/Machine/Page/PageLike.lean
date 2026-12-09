module

public import Silmaril.Machine.Page.Thms
public import Silmaril.Prelude.Page.Thms
public import Silmaril.Prelude.Page.BytesLikeAdapter
public import Silmaril.Proofs.Machine.Page.PageLike

/-! # `PageLike` interface for compressed kernel pages

This module connects `Silmaril.Machine.Page` (compressed kernel pages, #6712)
to `Silmaril.Prelude.Page` (generic `PageLike` foundation, #6714).

## `PageLike` instance

`Page h` is a `PageLike` page of exactly `2^h` bytes:

```
instance : PageLike (Page h) (2^h) where
  get p i := p.readFin i
  set p i b := p.updateFin i b
```

The generic parameter `h` is universally quantified — there is one instance for
every height, not seven per-alias instances. Resolution is unambiguous because
`Page` is an indexed inductive type and `2^h` is determined from `h`.

## Lawful policies

All three lawful policies hold for every height `h`:

| Law             | Statement                                                 |
|-----------------|-----------------------------------------------------------|
| `GetSetSame`    | `get (set p i b) i = b`                                   |
| `GetSetOther`   | `i ≠ j → get (set p i b) j = get p j`                    |
| `SetToList`     | `toList (set p i b) = (toList p).set i.val b`             |

Proofs use `read_update_eq` / `read_update_ne` from `Machine.Page.Thms`.

## Named `BytesLike` adapter (explicit, no global blanket reliance)

`Page.bytesLike h : BytesLike (Page h)` is a named function that explicitly
threads `instPageLike h` through `PageLike.pageBytesLike`:

```
Page.bytesLike h = @PageLike.pageBytesLike (Page h) (2^h) (instPageLike h)
```

This is **not** a registered global `@[instance]`.  Callers that need
`BytesLike (Page h)` in a local context use:

```lean
local instance : BytesLike (Page h) := Page.bytesLike h
```

or pass the term explicitly.  The adapter chain is explicit and does not depend
on any blanket `BytesLike P` instance in the foundation.

Denotation: its `toByteList p = PageLike.toList p = List.ofFn (get p)`, built
lazily — `get` (= `readFin`) on a uniform page is O(1); on a branch page it
descends the tree at each call.  No eager flattening of a 2^30-byte page happens.

This module does **not** register a global `BytesLike.Injective` instance for
`Page h`, because `Page` lacks structural extensionality: two trees with
different shapes may carry the same bytes (e.g. after `mkBranch` collapse).

## Token spelling (Formats-region adapter, no Machine→Formats import)

`Silmaril.Formats.Tokenization.Page.Family.fixedWidth` can produce a fixed-width
spelling family from any `encode : Token → P` where `[PageLike P n]`.
Once this module is imported in a Formats-or-higher context, the following
expression is well-typed:

```lean
-- (in a Formats-region module that imports Machine.Page.PageLike)
open Silmaril.Formats.Tokenization in
def page4KSpelling : Family Page4K :=
  fixedWidth (@id Page4K)
```

The token exercise is provided in a Machine-region test using generic `PageLike`
operations (see `Silmaril.Machine.Page.PageLikeTests`).

## Multi-level descent

`Page.subpage p i` extracts the `i`-th subpage of height `h` from `p : Page (h + k)`.
The result is a `Page h` covering bytes `[i.val * 2^h, (i.val + 1) * 2^h)` of `p`.

**Uniform fast path**: `(.uniform b).subpage i = .uniform b` — the descent
traverses `k` nodes without ever splitting a uniform.

**Cross-size example**: a `Page4K = Page 12` can be viewed as 8 × `Page512 = Page 9`
subpages.  With `k = 3`, `h = 9`, each `subpage ⟨i, _⟩` extracts 512 bytes;
`subpage_read` guarantees byte `j` of subpage `i` equals byte `512*i + j` of the
parent page.

## Conversion cost summary

| Operation                    | Cost                                          |
|------------------------------|-----------------------------------------------|
| `PageLike.get (Page h) i`    | O(h) — descends to the byte leaf              |
| `PageLike.set (Page h) i b`  | O(h) — path-copying from root to leaf         |
| `PageLike.toList (Page h)`   | O(2^h) in general; O(h) if uniform            |
| `Page.subpage (height k)`    | O(k) tree descent; O(1) if uniform            |
| `BytesLike.toByteList`       | Same as `toList` — O(2^h) in general          |
-/

-- `Page.X` inside `namespace Silmaril.Machine.Page` deliberately double-prefixes
-- `Page` to put methods under `Silmaril.Machine.Page.Page.X` for dot notation.
set_option linter.dupNamespace false

@[expose] public section

namespace Silmaril.Machine.Page

open Silmaril.Proofs.Machine.Page

/-! ## `PageLike (Page h) (2^h)` instance and law instances -/

/-- A compressed kernel page is a fixed-width byte page of exactly `2^h` bytes.

`get p i = p.readFin i` and `set p i b = p.updateFin i b`. -/
instance instPageLike (h : Nat) : PageLike (Page h) (2 ^ h) where
  get p i := p.readFin i
  set p i b := p.updateFin i b

/-- Get-after-set at the same index returns the written byte.
Proof: `read_update_eq` from `Machine.Page.Thms`. -/
instance instGetSetSamePage (h : Nat) : PageLike.GetSetSame (Page h) (2 ^ h) where
  get_set_same p i b := read_update_eq p i.val i.isLt b

/-- Get-after-set at a different index is unaffected.
Proof: `read_update_ne` from `Machine.Page.Thms`. -/
instance instGetSetOtherPage (h : Nat) : PageLike.GetSetOther (Page h) (2 ^ h) where
  get_set_other p i j b hij :=
    read_update_ne p i.val j.val i.isLt j.isLt (fun heq => hij (Fin.ext heq)) b

/-- `toList (set p i b) = (toList p).set i.val b` for any `Page h`.

Derived from `GetSetSame` and `GetSetOther` via `PageLike.instSetToListOfLaws`
from `Silmaril.Prelude.Page.Thms`. -/
instance instSetToListPage (h : Nat) : PageLike.SetToList (Page h) (2 ^ h) :=
  PageLike.instSetToListOfLaws

/-! ## Re-export: `Page.subpage` in the Machine.Page namespace -/

/-- Extract the `i`-th subpage of height `h` from `p : Page (h + k)`.
Navigates `k` levels, following the bit-pattern of `i`.

See `Silmaril.Proofs.Machine.Page.subpage` for the implementation
and `subpage_read` for the semantic round-trip theorem.

**Uniform fast path**: `(.uniform b).subpage i = .uniform b`. -/
def Page.subpage {h k : Nat} (p : Page (h + k)) (i : Fin (2 ^ k)) : Page h :=
  Silmaril.Proofs.Machine.Page.subpage p i

/-! ## Re-export: semantic round-trip -/

/-- Byte at position `j` in subpage `i` equals byte `i.val * 2^h + j` in the
parent page. -/
theorem subpage_read {h k : Nat} (p : Page (h + k)) (i : Fin (2 ^ k))
    (j : Nat) (hj : j < 2 ^ h) :
    (p.subpage i).read j = p.read (i.val * 2 ^ h + j) :=
  Silmaril.Proofs.Machine.Page.subpage_read p i j hj

/-- A uniform page yields uniform subpages. -/
theorem subpage_uniform {h k : Nat} (b : UInt8) (i : Fin (2 ^ k)) :
    (Page.uniform b : Page (h + k)).subpage i = .uniform b :=
  Silmaril.Proofs.Machine.Page.subpage_uniform b i

/-- Uniform subpages have nodeCount 1 (O(1) cost). -/
theorem subpage_nodeCount_uniform {h k : Nat} (b : UInt8) (i : Fin (2 ^ k)) :
    (Page.subpage (Page.uniform b : Page (h + k)) i).nodeCount = 1 :=
  Silmaril.Proofs.Machine.Page.subpage_nodeCount_uniform b i

/-! ## Named `BytesLike` adapter -/

/-- Named `BytesLike` adapter for `Page h`.

**Adapter chain** (explicit):
```
Page.bytesLike h = @PageLike.pageBytesLike (Page h) (2^h) (instPageLike h)
```

Not a registered global `@[instance]`.  Built via `PageLike.pageBytesLike` from
`Silmaril.Prelude.Page.BytesLikeAdapter`, which requires only `[PageLike P n]`.

To bring it into scope locally:
```lean
local instance : BytesLike (Page h) := Page.bytesLike h
``` -/
@[reducible] def Page.bytesLike (h : Nat) : BytesLike (Page h) :=
  @PageLike.pageBytesLike (Page h) (2 ^ h) (instPageLike h)

end Silmaril.Machine.Page
