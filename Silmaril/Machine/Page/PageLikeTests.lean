module

import Silmaril.Machine.Page.PageLike

/-! # `PageLike` integration tests for compressed kernel pages

Checks that:

1. The `PageLike (Page h) (2^h)` instance and all three law instances resolve
   for the named aliases.
2. `BytesLike (Page h)` is available via the generic `instBytesLikePage`
   adapter, without registering a custom global instance.
3. The `Page.subpage` multi-level descent computes correctly, using theorem
   applications and the semantic round-trip.
4. Cross-size example: `Page4K = Page 12` viewed as 8 × `Page 9` subpages.

## Instance scope

Instances are **not** global blanket instances.  `BytesLike` is the generic
`instBytesLikePage` from `Prelude.Page.BytesLikeAdapter`; it fires for any
`[PageLike P n]`, which includes our `Page h` instance.

Token-spelling note: once this module's `PageLike` instance is in scope, the
expression `Formats.Tokenization.fixedWidth (@id Page4K)` is well-typed in a
Formats-region context (see the note in `Machine.Page.PageLike`). No
Machine→Formats import is introduced here.
-/

open Silmaril Silmaril.Machine.Page PageLike

namespace Silmaril.Machine.Page.PageLikeTests

/-! ### 1. Instance availability for named aliases -/

section InstanceChecks

/-- `Page4K` is a `PageLike` page of `2^12` bytes. -/
example : PageLike Page4K (2 ^ 12) := inferInstance

/-- `Page512` is a `PageLike` page of `2^9` bytes. -/
example : PageLike Page512 (2 ^ 9) := inferInstance

/-- `Page1G` is a `PageLike` page of `2^30` bytes. -/
example : PageLike Page1G (2 ^ 30) := inferInstance

/-- `GetSetSame` holds for `Page4K`. -/
example : GetSetSame Page4K (2 ^ 12) := inferInstance

/-- `GetSetOther` holds for `Page4K`. -/
example : GetSetOther Page4K (2 ^ 12) := inferInstance

/-- `SetToList` holds for `Page4K`. -/
example : SetToList Page4K (2 ^ 12) := inferInstance

/-- The generic instance covers all heights, e.g. height 1 (2 bytes). -/
example : PageLike (Page 1) (2 ^ 1) := inferInstance

end InstanceChecks

/-! ### 2. BytesLike adapter (named explicit adapter, no global blanket reliance)

`Page.bytesLike h : BytesLike (Page h)` is built as
`@PageLike.pageBytesLike (Page h) (2^h) (instPageLike h)` — explicit, not via
`inferInstance`.  Valid whether or not a blanket `BytesLike` instance exists in
the foundation; the adapter chain is explicit. -/

section BytesLikeChecks

/-- `Page4K` has a `BytesLike` adapter via the named `Page.bytesLike`. -/
example : BytesLike Page4K := Page.bytesLike 12

/-- Linkage check: `Page.bytesLike 12` is definitionally equal to threading
`PageLike.pageBytesLike` through `instPageLike 12`.  Documents the exact adapter chain. -/
example : Page.bytesLike 12 = @PageLike.pageBytesLike Page4K (2 ^ 12) (instPageLike 12) := rfl

/-- A uniform `Page4K` has a 4096-byte `toList` length. -/
example : (toList (Page.zero : Page4K)).length = 4096 := length_toList _

/-- `get` agrees with `toList` at every position. -/
example (i : Fin 4096) :
    (toList (Page.zero : Page4K))[i.val]'(by rw [length_toList]; exact i.isLt) =
    get (Page.zero : Page4K) i :=
  getElem_toList (Page.zero : Page4K) i

/-- `get` on `Page.zero` returns 0 at every position. -/
example (i : Fin 4096) : get (Page.zero : Page4K) i = 0 := rfl

end BytesLikeChecks

/-! ### 3. Semantic read-write laws -/

section LawChecks

/-- GetSetSame on `Page4K`. -/
example : get (set (Page.zero : Page4K) ⟨0, by decide⟩ 42) ⟨0, by decide⟩ = 42 :=
  get_set_same _ _ _

/-- GetSetOther on `Page4K`. -/
example : get (set (Page.zero : Page4K) ⟨0, by decide⟩ 42) ⟨1, by decide⟩ =
    get (Page.zero : Page4K) ⟨1, by decide⟩ :=
  get_set_other _ ⟨0, by decide⟩ ⟨1, by decide⟩ _ (by decide)

/-- SetToList on a small page (height 2 = 4 bytes). -/
example (p : Page 2) (b : UInt8) :
    toList (set p ⟨1, by decide⟩ b) = (toList p).set 1 b :=
  set_toList p ⟨1, by decide⟩ b

end LawChecks

/-! ### 4. Multi-level descent: `Page 12` as 8 × `Page 9` subpages

`Page4K = Page 12 = Page (9 + 3)`: `2^3 = 8` subpages each of size `Page 9 = Page512`. -/

section SubpageChecks

/-- Subpage 0 of a uniform page is uniform (fast path). -/
example : (Page.zero : Page4K).subpage (⟨0, by decide⟩ : Fin (2^3)) = (.uniform 0 : Page 9) :=
  subpage_uniform 0 _

/-- Subpage 7 (last) of a uniform page is uniform. -/
example : (Page.zero : Page4K).subpage (⟨7, by decide⟩ : Fin (2^3)) = (.uniform 0 : Page 9) :=
  subpage_uniform 0 _

/-- Uniform subpage has nodeCount 1 (O(1) cost). -/
example : ((Page.zero : Page4K).subpage (⟨3, by decide⟩ : Fin (2^3))).nodeCount = 1 :=
  subpage_nodeCount_uniform 0 _

/-- Semantic round-trip: byte `j` of subpage `i` equals byte `512*i + j` of the parent.
(`Page4K = Page (9 + 3)`, so `h = 9`, `k = 3`, `2^9 = 512`.) -/
theorem subpage_roundtrip (p : Page4K) (i : Fin (2^3)) (j : Fin (2^9)) :
    (p.subpage i).readFin j =
    p.readFin ⟨i.val * 512 + j.val, by have := i.isLt; have := j.isLt; omega⟩ := by
  simp only [Page.readFin]
  exact subpage_read p i j.val j.isLt

/-- After writing byte 100 (in subpage 0's range 0–511), subpage 0 sees the write. -/
theorem subpage_write_visible :
    (((Page.zero : Page4K).update 100 42).subpage (⟨0, by decide⟩ : Fin (2^3))).read 100 = 42 := by
  rw [subpage_read _ _ _ (by decide)]
  exact read_update_eq _ 100 (by decide) 42

/-- Subpage 1 (bytes 512–1023) does not see a write to byte 100 (< 512). -/
theorem subpage_write_invisible :
    (((Page.zero : Page4K).update 100 42).subpage (⟨1, by decide⟩ : Fin (2^3))).read 0 = 0 := by
  rw [subpage_read _ _ _ (by decide)]
  -- byte 1 * 512 + 0 = 512 ≠ 100, so the write at 100 is invisible
  exact read_update_ne _ 100 512 (by decide) (by decide) (by decide) 42

/-- Offset agreement for the smallest non-trivial case (height 3 = 8 bytes):
    byte 0 of each of the 8 single-byte subpages of `Page 3` is correct. -/
example (i : Fin (2^3)) (p : Page 3) :
    (p.subpage i).readFin ⟨0, by decide⟩ =
    p.readFin ⟨i.val * 1 + 0, by have := i.isLt; omega⟩ := by
  simp only [Page.readFin]
  exact subpage_read p i 0 (by decide)

end SubpageChecks

end Silmaril.Machine.Page.PageLikeTests
