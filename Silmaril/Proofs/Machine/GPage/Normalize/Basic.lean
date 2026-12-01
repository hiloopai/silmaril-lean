module

public import Silmaril.Machine.GPage.Normalize.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-! # Generic normalisation: core proofs

Proofs for `Silmaril.Machine.GPage.Normalize.Thms`.

## Contents

* `read_normalize` — `(normalize p).read i = p.read i`.
* `normalize_idempotent` — `normalize (normalize p) = normalize p`.
* `normalize_uniform_iff` — `normalize p = uniform a ↔ ∀ i < 2^h, p.read i = a`.
* `normalize_ext` — equal reads imply equal normalizations; combined with
  `normalize_eq_imp_reads_eq` this gives the full extensional quotient.
-/

@[expose] public section

universe u

namespace Silmaril.Proofs.Machine.GPage.Normalize

open Silmaril.Machine.GPage

/-! ### Arithmetic helpers -/

private lemma two_pow_succ (h : Nat) : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by ring

private lemma lt_two_pow_succ_of_lt {h i : Nat} (hi : i < 2 ^ h) :
    i < 2 ^ (h + 1) := Nat.lt_of_lt_of_le hi (by norm_num)

private lemma sub_lt_two_pow {h i : Nat}
    (hge : 2 ^ h ≤ i) (hlt : i < 2 ^ (h + 1)) : i - 2 ^ h < 2 ^ h := by
  have := two_pow_succ h; omega

/-! ### Private helper: reading the normalize-branch match expression -/

/-- The match expression inside `normalize (.branch l r)` reads identically
to `(.branch l' r').read i`, i.e. `if i < 2^h then l'.read i else r'.read (i - 2^h)`. -/
private lemma normalize_match_read [DecidableEq α] {h : Nat}
    (l' r' : GPage α h) (i : Nat) :
    (match l', r' with
     | .uniform a, .uniform b => if _ : a = b then .uniform a else .branch l' r'
     | _, _ => .branch l' r').read i =
    if i < 2 ^ h then l'.read i else r'.read (i - 2 ^ h) := by
  cases l' with
  | uniform a =>
    cases r' with
    | uniform b =>
      by_cases hab : a = b
      · -- both uniform with same value: collapsed to uniform a
        -- (uniform a).read i = a; RHS = if ... then a else b = if ... then a else a = a
        simp only [hab, ↓reduceDIte, GPage.read, ite_self]
        split_ifs <;> exact hab
      · -- different uniforms: branch (uniform a) (uniform b)
        simp only [show ¬(a = b) from hab, ↓reduceDIte, GPage.read]
    | branch _ _ => simp only [GPage.read]
  | branch _ _ => simp only [GPage.read]

/-! ### Read coherence -/

/-- Normalisation preserves reads: `(normalize p).read i = p.read i`. -/
theorem read_normalize [DecidableEq α] :
    ∀ {h : Nat} (p : GPage α h) (i : Nat), (GPage.normalize p).read i = p.read i := by
  intro h
  induction h with
  | zero =>
    intro p i; cases p with | uniform a => rfl
  | succ h ih =>
    intro p i
    cases p with
    | uniform a => rfl
    | branch l r =>
      show (let l' := GPage.normalize l; let r' := GPage.normalize r;
            match l', r' with
            | .uniform a, .uniform b => if _ : a = b then .uniform a else .branch l' r'
            | _, _ => .branch l' r').read i = (.branch l r).read i
      rw [normalize_match_read]
      simp only [GPage.read]
      split_ifs with hlt
      · exact ih l i
      · exact ih r (i - 2 ^ h)

/-! ### Idempotence -/

/-- Normalising twice is the same as normalising once. -/
theorem normalize_idempotent [DecidableEq α] :
    ∀ {h : Nat} (p : GPage α h), GPage.normalize (GPage.normalize p) = GPage.normalize p := by
  intro h p
  induction p with
  | uniform a => rfl
  | branch l r ihl ihr =>
    -- ihl : normalize (normalize l) = normalize l
    -- ihr : normalize (normalize r) = normalize r
    -- We unfold normalize (branch l r) and case-split on its structure.
    -- In each case, re-normalizing uses ihl/ihr to close the goal.
    simp only [GPage.normalize]
    cases hl : GPage.normalize l with
    | uniform a =>
      -- normalize l = uniform a  →  normalize (normalize l) = normalize l = uniform a (by ihl, hl)
      -- (not needed explicitly; we'll use it via key below)
      cases hr : GPage.normalize r with
      | uniform b =>
        by_cases hab : a = b
        · -- normalize (branch l r) = uniform a; normalize (uniform a) = uniform a ✓
          simp [hab, GPage.normalize]
        · -- normalize (branch l r) = branch (uniform a) (uniform b)
          -- normalize (branch (uniform a) (uniform b)) = branch (uniform a) (uniform b)
          -- because normalize (uniform a) = uniform a, normalize (uniform b) = uniform b, a ≠ b
          simp only [show ¬ a = b from hab, ↓reduceDIte, GPage.normalize, hab, ↓reduceDIte]
      | branch l2 r2 =>
        -- normalize (branch l r) = branch (uniform a) (branch l2 r2)
        -- normalize (branch (uniform a) (branch l2 r2)):
        --   normalize (uniform a)      = uniform a
        --   normalize (branch l2 r2)   = normalize r  [since hl proves normalize r = branch l2 r2]
        --                              = normalize r  = branch l2 r2 by ihr+hr
        have key : GPage.normalize (.branch l2 r2 : GPage α h) = .branch l2 r2 := hr ▸ ihr
        simp only [GPage.normalize, key]
    | branch l1 r1 =>
      -- normalize l = branch l1 r1  →  normalize (branch l1 r1) = branch l1 r1 by ihl+hl
      have keyl : GPage.normalize (.branch l1 r1 : GPage α h) = .branch l1 r1 := hl ▸ ihl
      cases hr : GPage.normalize r with
      | uniform b =>
        -- normalize (branch l r) = branch (branch l1 r1) (uniform b)
        simp only [GPage.normalize, keyl]
      | branch l2 r2 =>
        -- normalize (branch l r) = branch (branch l1 r1) (branch l2 r2)
        have keyr : GPage.normalize (.branch l2 r2 : GPage α h) = .branch l2 r2 := hr ▸ ihr
        simp only [GPage.normalize, keyl, keyr]

/-! ### Uniform iff -/

/-- `normalize p = uniform a` if and only if every slot reads `a`. -/
theorem normalize_uniform_iff [DecidableEq α] :
    ∀ {h : Nat} (p : GPage α h) (a : α),
    GPage.normalize p = .uniform a ↔ ∀ i, i < 2 ^ h → p.read i = a := by
  intro h
  induction h with
  | zero =>
    intro p a
    cases p with
    | uniform b =>
      simp only [GPage.normalize]
      constructor
      · rintro ⟨rfl⟩; intro i hi; simp [GPage.read]
      · intro h; have := h 0 (by norm_num); simp [GPage.read] at this; exact congrArg _ this
  | succ h ih =>
    intro p a
    constructor
    · -- Forward: normalize p = uniform a → ∀ i < 2^(h+1), p.read i = a
      intro hn i hi
      calc p.read i = (GPage.normalize p).read i := (read_normalize p i).symm
        _ = (.uniform a : GPage α (h + 1)).read i := by rw [hn]
        _ = a := rfl
    · -- Backward: (∀ i < 2^(h+1), p.read i = a) → normalize p = uniform a
      intro hreads
      cases p with
      | uniform b =>
        have hba : b = a := by
          have := hreads 0 (by positivity)
          simpa [GPage.read] using this
        subst hba; simp [GPage.normalize]
      | branch l r =>
        simp only [GPage.normalize]
        -- normalize l = uniform a: all reads of l equal a
        rw [(ih l a).mpr]
        · -- normalize r = uniform a: all reads of r equal a
          rw [(ih r a).mpr]
          · simp
          · intro i hi
            have hsub : i + 2 ^ h < 2 ^ (h + 1) := by have := two_pow_succ h; omega
            have := hreads (i + 2 ^ h) hsub
            simp only [GPage.read, Nat.not_lt.mpr (Nat.le_add_left _ _),
                       Nat.add_sub_cancel] at this
            exact this
        · intro i hi
          have := hreads i (lt_two_pow_succ_of_lt hi)
          simp only [GPage.read, hi, ↓reduceIte] at this
          exact this

/-! ### Extensional quotient -/

/-- If two pages are extensionally equal (same reads), their normalizations agree. -/
theorem normalize_ext [DecidableEq α] :
    ∀ {h : Nat} (p q : GPage α h),
    (∀ i, i < 2 ^ h → p.read i = q.read i) →
    GPage.normalize p = GPage.normalize q := by
  intro h
  induction h with
  | zero =>
    intro p q hpq
    cases p with | uniform a =>
    cases q with | uniform b =>
    have hab : a = b := by
      have := hpq 0 (by norm_num); simpa [GPage.read] using this
    subst hab; rfl
  | succ h ih =>
    intro p q hpq
    -- Build witnesses for left-half and right-half read agreement
    -- Left halves: p's left side vs q's left side, both restricted to [0, 2^h)
    -- Right halves: p's right side vs q's right side, both on offset-adjusted indices
    cases p with
    | uniform a =>
      cases q with
      | uniform b =>
        -- Uniform case: a = b from hpq 0
        have hab : a = b := by
          have := hpq 0 (by positivity); simpa [GPage.read] using this
        subst hab; rfl
      | branch lq rq =>
        -- p = uniform a, q = branch lq rq
        -- normalize p = uniform a; need normalize q = uniform a
        -- All reads of lq equal a (from hpq i for i < 2^h)
        -- All reads of rq equal a (from hpq (i + 2^h) for i < 2^h)
        rw [(normalize_uniform_iff q a).mpr]
        · simp [GPage.normalize]
        · intro i hi
          have := hpq i (lt_two_pow_succ_of_lt hi)
          simp only [GPage.read, hi, ↓reduceIte] at this
          exact this.symm
    | branch lp rp =>
      cases q with
      | uniform b =>
        -- p = branch lp rp, q = uniform b
        -- Symmetric: normalize p = uniform b
        rw [show GPage.normalize (.uniform b : GPage α (h + 1)) = .uniform b from rfl]
        rw [(normalize_uniform_iff p b).mpr]
        intro i hi
        have := hpq i hi; simpa [GPage.read] using this.symm
      | branch lq rq =>
        -- p = branch lp rp, q = branch lq rq
        -- Left halves agree: lp vs lq on [0, 2^h)
        -- Right halves agree: rp vs rq on [0, 2^h) (shifted)
        have hpql : ∀ i, i < 2 ^ h → lp.read i = lq.read i := by
          intro i hi
          have := hpq i (lt_two_pow_succ_of_lt hi)
          simp only [GPage.read, hi, ↓reduceIte] at this
          exact this
        have hpqr : ∀ i, i < 2 ^ h → rp.read i = rq.read i := by
          intro i hi
          have hsub : i + 2 ^ h < 2 ^ (h + 1) := by have := two_pow_succ h; omega
          have := hpq (i + 2 ^ h) hsub
          simp only [GPage.read, Nat.not_lt.mpr (Nat.le_add_left _ _),
                     Nat.add_sub_cancel] at this
          exact this
        -- IH gives normalize lp = normalize lq and normalize rp = normalize rq
        have ihl := ih lp lq hpql
        have ihr := ih rp rq hpqr
        -- Both normalize expansions have the same subtree normalizations → rewrite closes goal
        simp only [GPage.normalize, ihl, ihr]

/-- Equal normalizations imply equal reads (forward direction of the full iff). -/
theorem normalize_eq_imp_reads_eq [DecidableEq α] {h : Nat} (p q : GPage α h) (i : Nat)
    (hi : i < 2 ^ h) (heq : GPage.normalize p = GPage.normalize q) :
    p.read i = q.read i :=
  (read_normalize p i).symm.trans (heq ▸ read_normalize q i)

/-- Full extensional quotient: `normalize p = normalize q ↔ ∀ i < 2^h, p.read i = q.read i`. -/
theorem normalize_eq_iff_reads_eq [DecidableEq α] {h : Nat} (p q : GPage α h) :
    GPage.normalize p = GPage.normalize q ↔ ∀ i, i < 2 ^ h → p.read i = q.read i :=
  ⟨fun heq i hi => normalize_eq_imp_reads_eq p q i hi heq,
   normalize_ext p q⟩

end Silmaril.Proofs.Machine.GPage.Normalize
