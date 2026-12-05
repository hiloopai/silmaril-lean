module

public import Silmaril.Machine.Page.Normalize

/-! # Compressed kernel pages: normalization kernel checks

Deterministic kernel examples for `Silmaril.Machine.Page.Normalize`.
All examples are checked by the Lean kernel (`decide +kernel` or `rfl`).
Nothing is evaluated natively.  No page is ever fully expanded to `2^h` bytes.

## Examples

1. **Two raw representations of a uniform page** — a `uniform 0` and a
   `branch (uniform 0) (uniform 0)` both normalize to `uniform 0`.

2. **Large uniform page without expansion** — `normalize (uniform 0 : Page1G)`
   returns `uniform 0` in O(1); the kernel never expands `2^30` bytes.

3. **Canonical round-trip** — `CanonicalPage` operations preserve read/write laws.

4. **Idempotency** — `normalize (normalize p) = normalize p` on concrete pages.
-/

@[expose] public section

namespace Silmaril.Machine.Page.NormalizeChecks

open Silmaril.Machine.Page       -- brings Normal, normalize, and all Page aliases into scope
open Silmaril.Machine (CanonicalPage)

/-! ### 1. Two raw representations of the same uniform page -/

/-- `uniform 0 : Page 1` is already normal; `normalize` is a no-op. -/
example : normalize (Page.uniform 0 : Page 1) = .uniform 0 := rfl

/-- `branch (uniform 0) (uniform 0) : Page 1` is non-normal.
    `normalize` collapses the equal-uniform siblings to `uniform 0`. -/
example : normalize (Page.branch (Page.uniform 0) (Page.uniform 0) : Page 1) =
    .uniform 0 := rfl

/-- The two structurally different raw pages normalize to the same canonical tree. -/
example : normalize (Page.uniform 0 : Page 1) =
    normalize (Page.branch (Page.uniform 0) (Page.uniform 0)) := rfl

/-- Deeper non-normal tree at height 2: nested equal-uniform branches collapse. -/
example : normalize
    (Page.branch
      (Page.branch (Page.uniform 0) (Page.uniform 0))
      (Page.uniform 0) : Page 2) =
    .uniform 0 := rfl

/-- A page with distinct leaves at height 2 is already normal; `normalize` is
    the identity (no over-collapsing). -/
example : normalize
    (Page.branch
      (Page.branch (Page.uniform 0) (Page.uniform 1))
      (Page.uniform 0) : Page 2) =
    Page.branch
      (Page.branch (Page.uniform 0) (Page.uniform 1))
      (Page.uniform 0) := rfl

/-! ### 2. Large uniform page without expansion -/

/-- `normalize` on a 1 GiB zero page returns `uniform 0`; the kernel
    confirms O(1) normalization cost — no byte expansion occurs. -/
example : normalize (Page.zero : Page1G) = .uniform 0 := rfl

/-- Same statement for `uniform 0` explicitly: definitional reduction by `rfl`. -/
example : normalize (Page.uniform 0 : Page1G) = .uniform 0 := rfl

/-- `CanonicalPage.fromRaw` on a `Page1G` zero page gives the canonical zero. -/
example : (CanonicalPage.fromRaw (Page.zero : Page1G)).val = .uniform 0 := rfl

/-- The normality certificate is trivially discharged for a uniform page. -/
example : Normal (Page.zero : Page1G) :=
  normalize_is_normal (Page.zero : Page1G)

/-! ### 3. CanonicalPage round-trip and read/write laws -/

/-- `CanonicalPage.fromRaw` on a zero `Page4K` reads as 0 at any in-bounds index. -/
example : (CanonicalPage.fromRaw (Page.zero : Page4K)).read 0 = 0 := by decide +kernel

/-- Read-after-write in a canonical page. -/
example :
    let cp : CanonicalPage 12 := CanonicalPage.fromRaw (Page.zero : Page4K)
    (cp.update 100 42).read 100 = 42 := by decide +kernel

/-- Non-updated byte is unchanged. -/
example :
    let cp : CanonicalPage 12 := CanonicalPage.fromRaw (Page.zero : Page4K)
    (cp.update 100 42).read 101 = 0 := by decide +kernel

/-- `fromRaw_val_of_normal`: wrapping an already-normal page is an identity on `.val`. -/
example : (CanonicalPage.fromRaw (Page.zero : Page4K)).val = Page.zero := rfl

/-! ### 4. Idempotency on concrete pages -/

/-- Normalizing a uniform page twice is a no-op. -/
example (b : UInt8) : normalize (normalize (Page.uniform b : Page4K)) =
    normalize (Page.uniform b : Page4K) := rfl

/-- Normalizing a collapsed non-normal page is idempotent. -/
example : normalize (normalize
    (Page.branch (Page.uniform 0) (Page.uniform 0) : Page 1)) =
    normalize (Page.branch (Page.uniform 0) (Page.uniform 0) : Page 1) := rfl

/-! ### 5. Qualified `Page.normalize` without opening the Proofs namespace -/
-- These use the `Page.normalize` abbrev exported from `Silmaril.Machine.Page`.
-- Only `Silmaril.Machine.Page` is opened; `Silmaril.Proofs.Machine.Page` is not.

section QualifiedSpelling
open Silmaril.Machine.Page

/-- Explicit `Page.normalize` qualified spelling. -/
example : Page.normalize (Page.uniform 0 : Page 1) = .uniform 0 := rfl

/-- Dot-notation `p.normalize` works via the qualified alias. -/
example : (Page.uniform 0 : Page 1).normalize = .uniform 0 := rfl

/-- Large page O(1): qualified spelling confirms no byte expansion. -/
example : Page.normalize (Page.zero : Page1G) = .uniform 0 := rfl

/-- Collapsing branch: qualified spelling. -/
example : Page.normalize (Page.branch (Page.uniform 0) (Page.uniform 0) : Page 1) =
    .uniform 0 := rfl

end QualifiedSpelling

end Silmaril.Machine.Page.NormalizeChecks
