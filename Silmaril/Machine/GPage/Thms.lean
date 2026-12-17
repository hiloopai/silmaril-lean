module

public import Silmaril.Machine.GPage.Defs
import Silmaril.Proofs.Machine.GPage.Basic

/-! # Universe-polymorphic compressed pages: theorem header

Public theorems for `GPage α h`, re-exported from
`Silmaril.Proofs.Machine.GPage.Basic`. See `Silmaril.Machine.GPage.Defs` for
the type, constructors, and operations.

## Read laws

* `read_uniform` — `uniform a` reads `a` at every index.
* `read_mkBranch_left` — reading `mkBranch l r` with `i < 2^h` reads from `l`.
* `read_mkBranch_right` — reading `mkBranch l r` with `2^h ≤ i` reads from `r`.

## Normalization

* `mkBranch_norm` — equal uniforms collapse: `mkBranch (.uniform a) (.uniform a) = .uniform a`
  when `[LawfulBEq α]` holds.

## Update (read-after-write) laws

* `read_update_eq` — after `update p i v`, reading entry `i` returns `v`.
* `read_update_ne` — after `update p i v`, reading entry `j ≠ i` is unchanged.

## Map laws

* `read_map` — map is pointwise: `(map f p).read i = f (p.read i)`.
* `map_id` — `map id p = p`.
* `map_comp` — `map (g ∘ f) p = map g (map f p)`.
* `nodeCount_map` — map preserves the node count: `(map f p).nodeCount = p.nodeCount`.

## Safe Int-wrapper laws

* `get?_neg` — negative index yields `none`.
* `get?_overflow` — out-of-range index yields `none`.
* `get?_in_range` — in-range index yields `some (read p i.toNat)`.
* `store?_neg` / `store?_overflow` / `store?_in_range` — analogues for `store?`.

## Isomorphism with `Page h`

* `toPage_ofPage` — `ofPage (toPage p) = p` (structural).
* `ofPage_toPage` — `toPage (ofPage q) = q` (structural).
* `read_toPage` — `(toPage p).read i = p.read i`.
* `update_toPage` — `toPage (p.update i v) = (toPage p).update i v`.
-/

@[expose] public section

namespace Silmaril.Machine.GPage

universe u v

open Silmaril.Proofs.Machine.GPage
open Silmaril.Machine.Page

/-! ### Read laws -/

/-- `uniform a` reads `a` at every index. -/
theorem read_uniform {α : Type u} {h : Nat} (a : α) (i : Nat) :
    (GPage.uniform a : GPage α h).read i = a :=
  Silmaril.Proofs.Machine.GPage.read_uniform a i

/-- Reading `mkBranch l r` with index `i < 2^h` reads from the left half `l`. -/
theorem read_mkBranch_left {α : Type u} [BEq α] {h : Nat}
    (l r : GPage α h) (i : Nat) (hi : i < 2 ^ h) :
    (GPage.mkBranch l r).read i = l.read i :=
  Silmaril.Proofs.Machine.GPage.read_mkBranch_left l r i hi

/-- Reading `mkBranch l r` with index `2^h ≤ i` reads from the right half `r`.
Requires `[LawfulBEq α]` (the uniform-collapse case needs `al = ar`). -/
theorem read_mkBranch_right {α : Type u} [BEq α] [LawfulBEq α] {h : Nat}
    (l r : GPage α h) (i : Nat) (hge : 2 ^ h ≤ i) :
    (GPage.mkBranch l r).read i = r.read (i - 2 ^ h) :=
  Silmaril.Proofs.Machine.GPage.read_mkBranch_right l r i hge

/-! ### Normalization -/

/-- Equal uniform halves collapse to a single uniform.
Requires `[LawfulBEq α]` to ensure `a == a = true`. -/
theorem mkBranch_norm {α : Type u} [BEq α] [LawfulBEq α] {h : Nat} (a : α) :
    GPage.mkBranch (.uniform a) (.uniform a) = (.uniform a : GPage α (h + 1)) :=
  Silmaril.Proofs.Machine.GPage.mkBranch_norm a

/-! ### Update laws -/

/-- After updating entry `i` to `v`, reading entry `i` returns `v`.
Requires `[LawfulBEq α]` (via `read_mkBranch_right`). -/
theorem read_update_eq {α : Type u} [BEq α] [LawfulBEq α] {h : Nat}
    (p : GPage α h) (i : Nat) (hi : i < 2 ^ h) (v : α) :
    (p.update i v).read i = v :=
  Silmaril.Proofs.Machine.GPage.read_update_eq p i hi v

/-- After updating entry `i`, reading a different in-bounds entry `j` is unchanged.
Requires `[LawfulBEq α]` (via `read_mkBranch_right`). -/
theorem read_update_ne {α : Type u} [BEq α] [LawfulBEq α] {h : Nat}
    (p : GPage α h) (i j : Nat)
    (hi : i < 2 ^ h) (hj : j < 2 ^ h) (hij : i ≠ j) (v : α) :
    (p.update i v).read j = p.read j :=
  Silmaril.Proofs.Machine.GPage.read_update_ne p i j hi hj hij v

/-! ### Map laws -/

/-- Map is pointwise: `(map f p).read i = f (p.read i)`. -/
theorem read_map {α : Type u} {β : Type v} (f : α → β) {h : Nat}
    (p : GPage α h) (i : Nat) :
    (GPage.map f p).read i = f (p.read i) :=
  Silmaril.Proofs.Machine.GPage.read_map f p i

/-- `map id` is the identity. -/
theorem map_id {α : Type u} {h : Nat} (p : GPage α h) :
    GPage.map id p = p :=
  Silmaril.Proofs.Machine.GPage.map_id p

/-- `map (g ∘ f) = map g ∘ map f`. -/
theorem map_comp {α : Type u} {β : Type v} {γ : Type*} (g : β → γ) (f : α → β)
    {h : Nat} (p : GPage α h) :
    GPage.map (g ∘ f) p = GPage.map g (GPage.map f p) :=
  Silmaril.Proofs.Machine.GPage.map_comp g f p

/-- Map preserves the structural node count.
Map cannot create or destroy branch nodes; `uniform` stays `uniform` and
`branch` stays `branch`. Equal-child branches introduced by `f` remain
unnormalized until an explicit `normalize` call. -/
theorem nodeCount_map {α : Type u} {β : Type v} (f : α → β) {h : Nat} (p : GPage α h) :
    (GPage.map f p).nodeCount = p.nodeCount :=
  Silmaril.Proofs.Machine.GPage.nodeCount_map f p

/-! ### Safe Int-wrapper laws -/

/-- `get?` returns `none` for negative indices. -/
theorem get?_neg {α : Type u} {h : Nat} (p : GPage α h) (i : Int) (hi : i < 0) :
    p.get? i = none :=
  Silmaril.Proofs.Machine.GPage.get?_neg p i hi

/-- `get?` returns `none` for overflow indices (`i ≥ 2^h`). -/
theorem get?_overflow {α : Type u} {h : Nat} (p : GPage α h) (i : Int)
    (hnn : 0 ≤ i) (hov : 2 ^ h ≤ i.toNat) : p.get? i = none :=
  Silmaril.Proofs.Machine.GPage.get?_overflow p i hnn hov

/-- `get?` returns `some (read p i.toNat)` for in-range indices `0 ≤ i < 2^h`. -/
theorem get?_in_range {α : Type u} {h : Nat} (p : GPage α h) (i : Int)
    (hnn : 0 ≤ i) (hin : i.toNat < 2 ^ h) : p.get? i = some (p.read i.toNat) :=
  Silmaril.Proofs.Machine.GPage.get?_in_range p i hnn hin

/-- `store?` returns `none` for negative indices. -/
theorem store?_neg {α : Type u} [BEq α] {h : Nat} (p : GPage α h) (i : Int) (v : α)
    (hi : i < 0) : p.store? i v = none :=
  Silmaril.Proofs.Machine.GPage.store?_neg p i v hi

/-- `store?` returns `none` for overflow indices (`i ≥ 2^h`). -/
theorem store?_overflow {α : Type u} [BEq α] {h : Nat} (p : GPage α h) (i : Int) (v : α)
    (hnn : 0 ≤ i) (hov : 2 ^ h ≤ i.toNat) : p.store? i v = none :=
  Silmaril.Proofs.Machine.GPage.store?_overflow p i v hnn hov

/-- `store?` returns `some (update p i.toNat v)` for in-range indices. -/
theorem store?_in_range {α : Type u} [BEq α] {h : Nat} (p : GPage α h) (i : Int) (v : α)
    (hnn : 0 ≤ i) (hin : i.toNat < 2 ^ h) : p.store? i v = some (p.update i.toNat v) :=
  Silmaril.Proofs.Machine.GPage.store?_in_range p i v hnn hin

/-! ### Isomorphism with `Page h` -/

/-- `ofPage` is a right inverse of `toPage`: the round-trip is `id`. -/
theorem toPage_ofPage {h : Nat} (p : GPage UInt8 h) :
    GPage.ofPage (GPage.toPage p) = p :=
  Silmaril.Proofs.Machine.GPage.toPage_ofPage p

/-- `toPage` is a right inverse of `ofPage`: the round-trip is `id`. -/
theorem ofPage_toPage {h : Nat} (p : Page h) :
    GPage.toPage (GPage.ofPage p) = p :=
  Silmaril.Proofs.Machine.GPage.ofPage_toPage p

/-- Read coherence: `toPage` preserves the read function. -/
theorem read_toPage {h : Nat} (p : GPage UInt8 h) (i : Nat) :
    (GPage.toPage p).read i = p.read i :=
  Silmaril.Proofs.Machine.GPage.read_toPage p i

/-- Update coherence: `toPage` commutes with `update`. -/
theorem update_toPage {h : Nat} (p : GPage UInt8 h) (i : Nat) (v : UInt8) :
    GPage.toPage (p.update i v) = (GPage.toPage p).update i v :=
  Silmaril.Proofs.Machine.GPage.update_toPage p i v

end Silmaril.Machine.GPage
