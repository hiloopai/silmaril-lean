module

public import Silmaril.Machine.GPage.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-! # Universe-polymorphic compressed pages: core proofs

Proofs for `Silmaril.Machine.GPage.Thms`.

## Contents

* `read_uniform` — `uniform a` reads `a` at every index.
* `mkBranch_read_eq` — `mkBranch l r` reads byte-for-byte as `branch l r`.
* `read_mkBranch_left` / `right` — corollaries.
* `mkBranch_norm` — normalization: equal uniforms collapse.
* `read_update_eq` — read-after-write at the updated index returns `v`.
* `read_update_ne` — read-after-write at a different index is unchanged.
* `read_map` — map is pointwise.
* `map_id` — `map id = id`.
* `map_comp` — `map (g ∘ f) = map g ∘ map f`.
* `get?_neg` / `get?_overflow` / `get?_in_range` — Int-wrapper laws.
* `store?_neg` / `store?_overflow` / `store?_in_range` — Int-wrapper laws.
* `toPage_ofPage` / `ofPage_toPage` — structural isomorphism round-trips.
* `read_toPage` — read coherence: `(toPage p).read i = p.read i`.
* `update_toPage` — update coherence: `toPage (p.update i v) = (toPage p).update i v`.
-/

@[expose] public section

namespace Silmaril.Proofs.Machine.GPage

universe u v

open Silmaril.Machine (GPage)
open Silmaril.Machine.GPage
open Silmaril.Machine.Page

/-! ### Arithmetic helpers (identical to `Proofs.Machine.Page`) -/

/-- `2^(h+1) = 2^h + 2^h`. -/
private lemma two_pow_succ (h : Nat) : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by ring

/-- The right-half offset `i - 2^h` is in range when `2^h ≤ i < 2^(h+1)`. -/
private lemma sub_lt_two_pow {h i : Nat}
    (hge : 2 ^ h ≤ i) (hlt : i < 2 ^ (h + 1)) : i - 2 ^ h < 2 ^ h := by
  have := two_pow_succ h; omega

/-! ### Basic read lemmas -/

@[simp] theorem read_uniform {α : Type u} {h : Nat} (a : α) (i : Nat) :
    (GPage.uniform a : GPage α h).read i = a := rfl

/-- `mkBranch l r` reads value-for-value identically to `branch l r`.
Requires `[LawfulBEq α]` because the uniform-collapse case (`al == ar = true`)
uses `eq_of_beq` to derive `al = ar`. -/
private lemma mkBranch_read_eq {α : Type u} [BEq α] [LawfulBEq α] {h : Nat}
    (l r : GPage α h) (i : Nat) :
    (GPage.mkBranch l r).read i = (GPage.branch l r).read i := by
  cases l with
  | uniform al =>
    cases r with
    | uniform ar =>
      simp only [GPage.mkBranch]
      split_ifs with hb
      · simp [GPage.read, eq_of_beq hb]
      · rfl
    | branch _ _ => rfl
  | branch _ _ => rfl

/-- Reading `mkBranch l r` with index `i < 2^h` reads from the left half `l`.
Proved directly (no `LawfulBEq` needed: the `i < 2^h` case never inspects the
uniform-collapse value). -/
theorem read_mkBranch_left {α : Type u} [BEq α] {h : Nat}
    (l r : GPage α h) (i : Nat) (hi : i < 2 ^ h) :
    (GPage.mkBranch l r).read i = l.read i := by
  cases l with
  | uniform al =>
    cases r with
    | uniform ar =>
      simp only [GPage.mkBranch]
      split_ifs with hb
      · simp [GPage.read]
      · simp [GPage.read, hi]
    | branch _ _ => simp [GPage.mkBranch, GPage.read, hi]
  | branch _ _ => simp [GPage.mkBranch, GPage.read, hi]

/-- Reading `mkBranch l r` with index `2^h ≤ i` reads from the right half `r`.
Requires `[LawfulBEq α]` via `mkBranch_read_eq`. -/
theorem read_mkBranch_right {α : Type u} [BEq α] [LawfulBEq α] {h : Nat}
    (l r : GPage α h) (i : Nat) (hge : 2 ^ h ≤ i) :
    (GPage.mkBranch l r).read i = r.read (i - 2 ^ h) := by
  rw [mkBranch_read_eq]
  simp only [GPage.read]
  split_ifs with hlt
  · exact absurd hlt (Nat.not_lt.mpr hge)
  · rfl

/-! ### Normalization -/

/-- The smart constructor collapses two identical uniform halves when
`[LawfulBEq α]` holds. -/
theorem mkBranch_norm {α : Type u} [BEq α] [LawfulBEq α] {h : Nat} (a : α) :
    GPage.mkBranch (.uniform a) (.uniform a) = (.uniform a : GPage α (h + 1)) := by
  simp [GPage.mkBranch]

/-! ### Read-after-update -/

/-- The updated entry reads back correctly.
Requires `[LawfulBEq α]` because the proof uses `read_mkBranch_right`. -/
theorem read_update_eq {α : Type u} [BEq α] [LawfulBEq α] :
    ∀ {h : Nat} (p : GPage α h) (i : Nat), i < 2 ^ h →
    ∀ (v : α), (p.update i v).read i = v := by
  intro h
  induction h with
  | zero =>
    intro p i hi v
    simp only [Nat.pow_zero] at hi
    have hi0 : i = 0 := by omega
    subst hi0
    cases p with
    | uniform _ => simp [GPage.update]
  | succ h ih =>
    intro p i hi v
    cases p with
    | uniform a =>
      simp only [GPage.update]
      split_ifs with hlt
      · rw [read_mkBranch_left _ _ _ hlt]
        exact ih (.uniform a) i hlt v
      · have hge : 2 ^ h ≤ i := Nat.le_of_not_lt hlt
        rw [read_mkBranch_right _ _ _ hge]
        have hsub : i - 2 ^ h < 2 ^ h := sub_lt_two_pow hge hi
        exact ih (.uniform a) (i - 2 ^ h) hsub v
    | branch l r =>
      simp only [GPage.update]
      split_ifs with hlt
      · rw [read_mkBranch_left _ _ _ hlt]
        exact ih l i hlt v
      · have hge : 2 ^ h ≤ i := Nat.le_of_not_lt hlt
        rw [read_mkBranch_right _ _ _ hge]
        have hsub : i - 2 ^ h < 2 ^ h := sub_lt_two_pow hge hi
        exact ih r (i - 2 ^ h) hsub v

/-- A different in-bounds entry is unchanged by an update.
Requires `[LawfulBEq α]` because the proof uses `read_mkBranch_right`. -/
theorem read_update_ne {α : Type u} [BEq α] [LawfulBEq α] :
    ∀ {h : Nat} (p : GPage α h) (i j : Nat),
    i < 2 ^ h → j < 2 ^ h → i ≠ j → ∀ (v : α),
    (p.update i v).read j = p.read j := by
  intro h
  induction h with
  | zero =>
    intro p i j hi hj _ v
    simp only [Nat.pow_zero] at hi hj
    omega
  | succ h ih =>
    intro p i j hi hj hij v
    by_cases hlt_i : i < 2 ^ h
    · by_cases hlt_j : j < 2 ^ h
      · cases p with
        | uniform a =>
          simp only [GPage.update, ite_eq_left hlt_i]
          rw [read_mkBranch_left _ _ _ hlt_j]
          exact ih (.uniform a) i j hlt_i hlt_j hij v
        | branch l r =>
          simp only [GPage.update, ite_eq_left hlt_i]
          rw [read_mkBranch_left _ _ _ hlt_j]
          rw [ih l i j hlt_i hlt_j hij v]
          simp [GPage.read, hlt_j]
      · have hge_j : 2 ^ h ≤ j := Nat.le_of_not_lt hlt_j
        cases p with
        | uniform a =>
          simp only [GPage.update, ite_eq_left hlt_i]
          rw [read_mkBranch_right _ _ _ hge_j]
          simp [GPage.read]
        | branch l r =>
          simp only [GPage.update, ite_eq_left hlt_i]
          rw [read_mkBranch_right _ _ _ hge_j]
          simp [GPage.read, Nat.not_lt.mpr hge_j]
    · have hge_i : 2 ^ h ≤ i := Nat.le_of_not_lt hlt_i
      by_cases hlt_j : j < 2 ^ h
      · cases p with
        | uniform a =>
          simp only [GPage.update, ite_eq_right hlt_i]
          rw [read_mkBranch_left _ _ _ hlt_j]
          simp [GPage.read]
        | branch l r =>
          simp only [GPage.update, ite_eq_right hlt_i]
          rw [read_mkBranch_left _ _ _ hlt_j]
          simp [GPage.read, hlt_j]
      · have hge_j : 2 ^ h ≤ j := Nat.le_of_not_lt hlt_j
        have hsub_i : i - 2 ^ h < 2 ^ h := sub_lt_two_pow hge_i hi
        have hsub_j : j - 2 ^ h < 2 ^ h := sub_lt_two_pow hge_j hj
        have hsub_ne : i - 2 ^ h ≠ j - 2 ^ h := by omega
        cases p with
        | uniform a =>
          simp only [GPage.update, ite_eq_right hlt_i]
          rw [read_mkBranch_right _ _ _ hge_j]
          rw [ih (.uniform a) (i - 2 ^ h) (j - 2 ^ h) hsub_i hsub_j hsub_ne v]
          simp [GPage.read]
        | branch l r =>
          simp only [GPage.update, ite_eq_right hlt_i]
          rw [read_mkBranch_right _ _ _ hge_j]
          rw [ih r (i - 2 ^ h) (j - 2 ^ h) hsub_i hsub_j hsub_ne v]
          simp [GPage.read, Nat.not_lt.mpr hge_j]

/-! ### Map laws -/

/-- Map is pointwise: `(map f p).read i = f (p.read i)`. -/
theorem read_map {α : Type u} {β : Type v} (f : α → β) :
    ∀ {h : Nat} (p : GPage α h) (i : Nat), (GPage.map f p).read i = f (p.read i) := by
  intro h
  induction h with
  | zero =>
    intro p i; cases p with | uniform a => simp [GPage.map, GPage.read]
  | succ h ih =>
    intro p i
    cases p with
    | uniform a => simp [GPage.map, GPage.read]
    | branch l r =>
      simp only [GPage.map, GPage.read]
      split_ifs with hlt
      · exact ih l i
      · exact ih r (i - 2 ^ h)

/-- `map id = id` pointwise. -/
theorem map_id {α : Type u} : ∀ {h : Nat} (p : GPage α h), GPage.map id p = p := by
  intro h
  induction h with
  | zero =>
    intro p; cases p with | uniform a => rfl
  | succ h ih =>
    intro p; cases p with
    | uniform a => rfl
    | branch l r => simp [GPage.map, ih l, ih r]

/-- `map (g ∘ f) = map g ∘ map f` pointwise. -/
theorem map_comp {α : Type u} {β : Type v} {γ : Type*} (g : β → γ) (f : α → β) :
    ∀ {h : Nat} (p : GPage α h), GPage.map (g ∘ f) p = GPage.map g (GPage.map f p) := by
  intro h
  induction h with
  | zero =>
    intro p; cases p with | uniform a => rfl
  | succ h ih =>
    intro p; cases p with
    | uniform a => rfl
    | branch l r => simp [GPage.map, ih l, ih r]

/-- Map is structure-preserving: `nodeCount (map f p) = nodeCount p`.
Map cannot create or destroy branch nodes; equal-child branches introduced
by `f` remain unnormalized until an explicit `normalize` call. -/
theorem nodeCount_map {α : Type u} {β : Type v} (f : α → β) :
    ∀ {h : Nat} (p : GPage α h), (GPage.map f p).nodeCount = p.nodeCount := by
  intro h
  induction h with
  | zero =>
    intro p; cases p with | uniform a => rfl
  | succ h ih =>
    intro p; cases p with
    | uniform a => rfl
    | branch l r => simp [GPage.map, GPage.nodeCount, ih l, ih r]

/-! ### Int-wrapper laws -/

/-- `get?` returns `none` for negative indices. -/
theorem get?_neg {α : Type u} {h : Nat} (p : GPage α h) (i : Int) (hi : i < 0) :
    p.get? i = none := by
  unfold GPage.get?
  split_ifs with hcond
  · exact absurd hcond.1 (Int.not_le.mpr hi)
  · rfl

/-- `get?` returns `none` for overflow indices. -/
theorem get?_overflow {α : Type u} {h : Nat} (p : GPage α h) (i : Int)
    (hnn : 0 ≤ i) (hov : 2 ^ h ≤ i.toNat) : p.get? i = none := by
  unfold GPage.get?
  split_ifs with hcond
  · exact absurd hcond.2 (Nat.not_lt.mpr hov)
  · rfl

/-- `get?` returns `some (read p i.toNat)` for in-range indices. -/
theorem get?_in_range {α : Type u} {h : Nat} (p : GPage α h) (i : Int)
    (hnn : 0 ≤ i) (hin : i.toNat < 2 ^ h) : p.get? i = some (p.read i.toNat) := by
  simp [GPage.get?, hnn, hin]

/-- `store?` returns `none` for negative indices. -/
theorem store?_neg {α : Type u} [BEq α] {h : Nat} (p : GPage α h) (i : Int) (v : α)
    (hi : i < 0) : p.store? i v = none := by
  unfold GPage.store?
  split_ifs with hcond
  · exact absurd hcond.1 (Int.not_le.mpr hi)
  · rfl

/-- `store?` returns `none` for overflow indices. -/
theorem store?_overflow {α : Type u} [BEq α] {h : Nat} (p : GPage α h) (i : Int) (v : α)
    (hnn : 0 ≤ i) (hov : 2 ^ h ≤ i.toNat) : p.store? i v = none := by
  unfold GPage.store?
  split_ifs with hcond
  · exact absurd hcond.2 (Nat.not_lt.mpr hov)
  · rfl

/-- `store?` returns `some (update p i.toNat v)` for in-range indices. -/
theorem store?_in_range {α : Type u} [BEq α] {h : Nat} (p : GPage α h) (i : Int) (v : α)
    (hnn : 0 ≤ i) (hin : i.toNat < 2 ^ h) : p.store? i v = some (p.update i.toNat v) := by
  simp [GPage.store?, hnn, hin]

/-! ### Structural isomorphism with `Page h` -/

/-- `ofPage` is a right inverse of `toPage`. Definitional. -/
theorem toPage_ofPage : ∀ {h : Nat} (p : GPage UInt8 h), GPage.ofPage (GPage.toPage p) = p := by
  intro h
  induction h with
  | zero =>
    intro p; cases p with | uniform b => rfl
  | succ h ih =>
    intro p; cases p with
    | uniform b => rfl
    | branch l r => simp [GPage.toPage, GPage.ofPage, ih l, ih r]

/-- `toPage` is a right inverse of `ofPage`. Definitional. -/
theorem ofPage_toPage : ∀ {h : Nat} (p : Page h), GPage.toPage (GPage.ofPage p) = p := by
  intro h
  induction h with
  | zero =>
    intro p; cases p with | uniform b => rfl
  | succ h ih =>
    intro p; cases p with
    | uniform b => rfl
    | branch l r => simp [GPage.ofPage, GPage.toPage, ih l, ih r]

/-- Read coherence: `(toPage p).read i = p.read i`. -/
theorem read_toPage : ∀ {h : Nat} (p : GPage UInt8 h) (i : Nat),
    (GPage.toPage p).read i = p.read i := by
  intro h
  induction h with
  | zero =>
    intro p i; cases p with | uniform b => rfl
  | succ h ih =>
    intro p i
    cases p with
    | uniform b => simp [GPage.toPage, Page.read, GPage.read]
    | branch l r =>
      simp only [GPage.toPage, Page.read, GPage.read]
      split_ifs with hlt
      · exact ih l i
      · exact ih r (i - 2 ^ h)

/-- Update coherence via mkBranch coherence. -/
private lemma toPage_mkBranch {h : Nat} (l r : GPage UInt8 h) :
    GPage.toPage (GPage.mkBranch l r) = Page.mkBranch (GPage.toPage l) (GPage.toPage r) := by
  cases l with
  | uniform bl =>
    cases r with
    | uniform br =>
      unfold GPage.mkBranch Page.mkBranch
      -- Both smart constructors use `if bl == br then ...`; push toPage through.
      cases hbool : bl == br
      · -- bl == br = false: both ifs take the else branch (branch node).
        simp [hbool, GPage.toPage]
      · -- bl == br = true: both ifs take the then branch (uniform).
        simp [hbool, GPage.toPage]
    | branch _ _ => rfl
  | branch _ _ => rfl

/-- Update coherence: `toPage (p.update i v) = (toPage p).update i v`. -/
theorem update_toPage : ∀ {h : Nat} (p : GPage UInt8 h) (i : Nat) (v : UInt8),
    GPage.toPage (p.update i v) = (GPage.toPage p).update i v := by
  intro h
  induction h with
  | zero =>
    intro p i v; cases p with | uniform b => rfl
  | succ h ih =>
    intro p i v
    cases p with
    | uniform b =>
      -- RHS: (toPage (.uniform b : GPage UInt8 (h+1))).update i v
      --     = (.uniform b : Page (h+1)).update i v  (by rfl)
      -- Unfold both update definitions to expose the if-then-else.
      show GPage.toPage (GPage.update (.uniform b : GPage UInt8 (h + 1)) i v) =
           Page.update (.uniform b : Page (h + 1)) i v
      simp only [GPage.update, Page.update]
      split_ifs with hlt
      · rw [toPage_mkBranch, ih (.uniform b) i v]; simp [GPage.toPage]
      · rw [toPage_mkBranch, ih (.uniform b) (i - 2^h) v]; simp [GPage.toPage]
    | branch l r =>
      -- RHS: (toPage (.branch l r)).update i v
      --     = (.branch (toPage l) (toPage r)).update i v  (by rfl)
      show GPage.toPage (GPage.update (.branch l r : GPage UInt8 (h + 1)) i v) =
           Page.update (.branch (GPage.toPage l) (GPage.toPage r) : Page (h + 1)) i v
      simp only [GPage.update, Page.update]
      split_ifs with hlt
      · rw [toPage_mkBranch, ih l i v]
      · rw [toPage_mkBranch, ih r (i - 2^h) v]

end Silmaril.Proofs.Machine.GPage
