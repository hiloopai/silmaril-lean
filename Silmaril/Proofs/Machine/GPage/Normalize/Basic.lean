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
* `normalize_ext` — equal reads imply equal normalizations.
* `normalize_eq_imp_reads_eq` — equal normalizations imply equal reads.
* `normalize_eq_iff_reads_eq` — the full biconditional.
-/

@[expose] public section

namespace Silmaril.Proofs.Machine.GPage.Normalize

universe u

variable {α : Type u}

open Silmaril.Machine (GPage)
open Silmaril.Machine.GPage

/-! ### Arithmetic helpers -/

private lemma two_pow_succ (h : Nat) : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by ring

private lemma lt_two_pow_succ_of_lt {h i : Nat} (hi : i < 2 ^ h) :
    i < 2 ^ (h + 1) := Nat.lt_of_lt_of_le hi (by norm_num)

private lemma add_offset_lt {h i : Nat} (hi : i < 2 ^ h) : i + 2 ^ h < 2 ^ (h + 1) := by
  have := two_pow_succ h; omega

/-! ### Private helper: reading the normalize-branch match expression -/

/-- The match expression inside `normalize (.branch l r)` reads identically to
`if i < 2^h then l'.read i else r'.read (i - 2^h)` where `l' = normalize l`,
`r' = normalize r`. -/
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
      · -- collapsed to uniform a; both sides read a
        simp only [hab, ↓reduceDIte, GPage.read, ite_self]
        split_ifs <;> exact hab
      · -- stays as branch (uniform a) (uniform b)
        simp only [show ¬ a = b from hab, ↓reduceDIte, GPage.read]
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
    -- Key: if normalize l = uniform a, then normalize (uniform a) = uniform a = normalize l.
    --      So in every case, normalizing the result again gives the same result.
    simp only [GPage.normalize]
    cases hl : GPage.normalize l with
    | uniform a =>
      -- normalize (normalize l) = normalize l = uniform a  (by ihl + hl)
      cases hr : GPage.normalize r with
      | uniform b =>
        by_cases hab : a = b
        · -- normalize (branch l r) = uniform a; normalize (uniform a) = uniform a ✓
          simp [hab, GPage.normalize]
        · -- normalize (branch l r) = branch (uniform a) (uniform b)
          -- normalize (branch (uniform a) (uniform b)):
          --   normalize (uniform a) = uniform a
          --   normalize (uniform b) = uniform b
          --   a ≠ b → branch (uniform a) (uniform b) ✓
          simp only [show ¬ a = b from hab, ↓reduceDIte, GPage.normalize, hab, ↓reduceDIte]
      | branch l2 r2 =>
        -- normalize (branch l r) = branch (uniform a) (branch l2 r2)
        -- normalize (branch l2 r2) = normalize r' = normalize (normalize r) = normalize r  (by ihr)
        --                          = normalize r = branch l2 r2  (by hr)
        have key : GPage.normalize (.branch l2 r2 : GPage α h) = .branch l2 r2 := hr ▸ ihr
        simp only [GPage.normalize, key]
    | branch l1 r1 =>
      -- normalize (branch l1 r1) = normalize l' = normalize (normalize l) = normalize l (by ihl)
      --                          = normalize l = branch l1 r1 (by hl)
      have keyl : GPage.normalize (.branch l1 r1 : GPage α h) = .branch l1 r1 := hl ▸ ihl
      cases hr : GPage.normalize r with
      | uniform b =>
        -- normalize (branch l r) = branch (branch l1 r1) (uniform b); re-normalize = same ✓
        simp only [GPage.normalize, keyl]
      | branch l2 r2 =>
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
      constructor
      · intro h i hi; simp only [GPage.normalize] at h; obtain rfl := GPage.uniform.inj h; rfl
      · intro h; have := h 0 (by norm_num); simp only [GPage.read] at this
        simp only [GPage.normalize, this]
  | succ h ih =>
    intro p a
    constructor
    · -- forward: normalize p = uniform a → reads all equal a
      intro hn i hi
      calc p.read i = (GPage.normalize p).read i := (read_normalize p i).symm
        _ = (.uniform a : GPage α (h + 1)).read i := by rw [hn]
        _ = a := rfl
    · -- backward: reads all equal a → normalize p = uniform a
      intro hreads
      cases p with
      | uniform b =>
        have hba : b = a := by
          have := hreads 0 (by positivity); simpa [GPage.read] using this
        subst hba; simp [GPage.normalize]
      | branch l r =>
        -- normalize l = uniform a: all left reads equal a
        have hla : GPage.normalize l = .uniform a :=
          (ih l a).mpr fun i hi => by
            simpa [GPage.read, hi] using hreads i (lt_two_pow_succ_of_lt hi)
        -- normalize r = uniform a: all right reads equal a
        have hra : GPage.normalize r = .uniform a :=
          (ih r a).mpr fun i hi => by
            have := hreads (i + 2 ^ h) (add_offset_lt hi)
            simpa [GPage.read, Nat.not_lt.mpr (Nat.le_add_left _ _), Nat.add_sub_cancel]
              using this
        simp [GPage.normalize, hla, hra]

/-! ### Extensional quotient -/

/-- Equal reads imply equal normalizations. -/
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
    cases p with
    | uniform a =>
      cases q with
      | uniform b =>
        have hab : a = b := by
          have := hpq 0 (by positivity); simpa [GPage.read] using this
        subst hab; rfl
      | branch lq rq =>
        -- normalize (uniform a) = uniform a
        -- normalize (branch lq rq) = uniform a (since all reads equal a)
        have hq_unif : GPage.normalize (.branch lq rq) = .uniform a :=
          (normalize_uniform_iff (.branch lq rq) a).mpr fun i hi => by
            simpa [GPage.read, hi] using (hpq i (lt_two_pow_succ_of_lt hi)).symm
        simp [GPage.normalize, hq_unif]
    | branch lp rp =>
      cases q with
      | uniform b =>
        -- normalize (branch lp rp) = uniform b (since all reads equal b)
        -- normalize (uniform b) = uniform b
        have hp_unif : GPage.normalize (.branch lp rp) = .uniform b :=
          (normalize_uniform_iff (.branch lp rp) b).mpr fun i hi =>
            (hpq i hi).trans (by simp [GPage.read])
        simp [GPage.normalize, hp_unif]
      | branch lq rq =>
        -- left halves agree on [0, 2^h); right halves agree on [0, 2^h) (shifted)
        have hpql : ∀ i, i < 2 ^ h → lp.read i = lq.read i := by
          intro i hi
          have := hpq i (lt_two_pow_succ_of_lt hi)
          simpa [GPage.read, hi] using this
        have hpqr : ∀ i, i < 2 ^ h → rp.read i = rq.read i := by
          intro i hi
          have := hpq (i + 2 ^ h) (add_offset_lt hi)
          simpa [GPage.read, Nat.not_lt.mpr (Nat.le_add_left _ _), Nat.add_sub_cancel]
            using this
        -- IH gives equal normalizations for each half; rewriting closes the goal
        have ihl := ih lp lq hpql
        have ihr := ih rp rq hpqr
        simp only [GPage.normalize, ihl, ihr]

/-- Equal normalizations imply equal reads. -/
theorem normalize_eq_imp_reads_eq [DecidableEq α] {h : Nat} (p q : GPage α h) (i : Nat)
    (hi : i < 2 ^ h) (heq : GPage.normalize p = GPage.normalize q) :
    p.read i = q.read i :=
  (read_normalize p i).symm.trans (heq ▸ read_normalize q i)

/-- Full extensional quotient: `normalize p = normalize q ↔ ∀ i < 2^h, p.read i = q.read i`. -/
theorem normalize_eq_iff_reads_eq [DecidableEq α] {h : Nat} (p q : GPage α h) :
    GPage.normalize p = GPage.normalize q ↔ ∀ i, i < 2 ^ h → p.read i = q.read i :=
  ⟨fun heq i hi => normalize_eq_imp_reads_eq p q i hi heq, normalize_ext p q⟩

end Silmaril.Proofs.Machine.GPage.Normalize
