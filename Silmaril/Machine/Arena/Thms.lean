module

public import Silmaril.Machine.Arena.Defs
import Silmaril.Machine.GPage.Thms

/-! # Bounded integer-indexed arenas: theorem header

Laws for `Arena α h` derived directly from the `GPage` theorems.
Proofs are at most three lines each (one-liners), so they are kept inline per
the layout convention.

## Lookup laws

* `lookup_empty` — `empty` has all slots absent (`none`).
* `lookup_store_eq` — after `store a i v`, looking up `i` returns `some v`.
* `lookup_store_ne` — after `store a i v`, looking up `j ≠ i` is unchanged.
* `lookup_delete_eq` — after `delete a i`, looking up `i` returns `none`.
* `lookup_delete_ne` — after `delete a i`, looking up `j ≠ i` is unchanged.

## Int-wrapper laws (derived from `GPage.get?_*`)

* `lookupInt_neg` — negative index yields `none` (outer).
* `lookupInt_overflow` — out-of-range index yields `none` (outer).
* `lookupInt_in_range` — in-range index yields `some (lookup a i)`.

## Structural cost

* `nodeCount_empty` — `empty` has 1 node.
-/

@[expose] public section

namespace Silmaril.Machine.Arena

universe u

open Silmaril.Machine.GPage

/-! ### Lookup laws -/

/-- The empty arena has all slots absent. -/
theorem lookup_empty {α : Type u} {h : Nat} (i : Fin (2 ^ h)) :
    (Arena.empty (α := α) (h := h)).lookup i = none := rfl

/-- After `store a i v`, looking up slot `i` returns `some v`.
Requires `[LawfulBEq α]` (via `read_update_eq` / `read_mkBranch_right`). -/
theorem lookup_store_eq {α : Type u} [BEq α] [LawfulBEq α] {h : Nat}
    (a : Arena α h) (i : Fin (2 ^ h)) (v : α) :
    (a.store i v).lookup i = some v := by
  unfold Arena.store Arena.lookup GPage.updateFin GPage.readFin
  exact read_update_eq a i.val i.isLt (some v)

/-- After `store a i v`, looking up a different slot `j` is unchanged.
Requires `[LawfulBEq α]` (via `read_update_ne` / `read_mkBranch_right`). -/
theorem lookup_store_ne {α : Type u} [BEq α] [LawfulBEq α] {h : Nat}
    (a : Arena α h) (i j : Fin (2 ^ h)) (hij : i ≠ j) (v : α) :
    (a.store i v).lookup j = a.lookup j := by
  unfold Arena.store Arena.lookup GPage.updateFin GPage.readFin
  exact read_update_ne a i.val j.val i.isLt j.isLt (mt Fin.ext hij) (some v)

/-- After `delete a i`, looking up slot `i` returns `none`.
Requires `[LawfulBEq α]` (via `read_update_eq` / `read_mkBranch_right`). -/
theorem lookup_delete_eq {α : Type u} [BEq α] [LawfulBEq α] {h : Nat}
    (a : Arena α h) (i : Fin (2 ^ h)) :
    (a.delete i).lookup i = none := by
  unfold Arena.delete Arena.lookup GPage.updateFin GPage.readFin
  exact read_update_eq a i.val i.isLt none

/-- After `delete a i`, looking up a different slot `j` is unchanged.
Requires `[LawfulBEq α]` (via `read_update_ne` / `read_mkBranch_right`). -/
theorem lookup_delete_ne {α : Type u} [BEq α] [LawfulBEq α] {h : Nat}
    (a : Arena α h) (i j : Fin (2 ^ h)) (hij : i ≠ j) :
    (a.delete i).lookup j = a.lookup j := by
  unfold Arena.delete Arena.lookup GPage.updateFin GPage.readFin
  exact read_update_ne a i.val j.val i.isLt j.isLt (mt Fin.ext hij) none

/-! ### Int-wrapper laws -/

/-- `lookupInt` returns `none` for negative indices. -/
theorem lookupInt_neg {α : Type u} {h : Nat} (a : Arena α h) (i : Int) (hi : i < 0) :
    a.lookupInt i = none :=
  get?_neg a i hi

/-- `lookupInt` returns `none` for overflow indices (`i ≥ 2^h`). -/
theorem lookupInt_overflow {α : Type u} {h : Nat} (a : Arena α h) (i : Int)
    (hnn : 0 ≤ i) (hov : 2 ^ h ≤ i.toNat) :
    a.lookupInt i = none :=
  get?_overflow a i hnn hov

/-- `lookupInt` returns `some (lookup a ⟨i.toNat, _⟩)` for in-range indices. -/
theorem lookupInt_in_range {α : Type u} {h : Nat} (a : Arena α h) (i : Int)
    (hnn : 0 ≤ i) (hin : i.toNat < 2 ^ h) :
    a.lookupInt i = some (a.lookup ⟨i.toNat, hin⟩) :=
  get?_in_range a i hnn hin

/-! ### Structural cost -/

/-- The empty arena has exactly 1 node. -/
theorem nodeCount_empty {α : Type u} {h : Nat} :
    (Arena.empty (α := α) (h := h)).nodeCount = 1 := rfl

end Silmaril.Machine.Arena
