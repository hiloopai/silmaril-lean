module

public import Silmaril.Machine.Page.Defs

/-! # Compressed kernel pages: normalization proofs

Proofs for `Silmaril.Machine.Page.Normalize`.

## Contents

* `mkBranch_normal` — `mkBranch` preserves `Normal`.
* `normalize_read` — `normalize` preserves every byte read.
* `normalize_normal` — `normalize p` satisfies `Normal`.
* `normalize_fixes_normal` — `normalize` is the identity on pages satisfying `Normal`.
* `normalize_idem` — `normalize (normalize p) = normalize p`.
* `normal_uniq` — two `Normal` pages with identical reads are structurally equal.
* `uniform_ne_branch` — a `Normal` branch cannot read as a uniform page.
* `normalize_eq_iff` — `normalize p = normalize q ↔ ∀ i < 2^h, p.read i = q.read i`.
* `update_normal` — `Page.update` preserves `Normal`.
-/

@[expose] public section

namespace Silmaril.Proofs.Machine.Page

open Silmaril.Machine.Page

/-! ### Normal form predicate -/

/-- `Normal p` holds when every `branch` node in `p` has children that are
*not* both the same `uniform` value.  This is the invariant maintained by
`mkBranch`. -/
inductive Normal : {h : Nat} → Page h → Prop where
  | uniform {h : Nat} (b : UInt8) : Normal (Page.uniform b : Page h)
  | branch {h : Nat} {l r : Page h}
      (hl  : Normal l)
      (hr  : Normal r)
      (hne : ¬ ∃ b : UInt8, l = Page.uniform b ∧ r = Page.uniform b) :
      Normal (Page.branch l r)

/-! ### Normalization function -/

/-- Rebuild `p` bottom-up using `mkBranch`, collapsing equal-uniform siblings. -/
def normalize : {h : Nat} → Page h → Page h
  | _, .uniform b  => .uniform b
  | _, .branch l r => Page.mkBranch (normalize l) (normalize r)

/-! ### Arithmetic helpers -/

private lemma two_pow_succ (h : Nat) : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by
  rw [Nat.pow_succ]; omega

private lemma two_pow_pos : ∀ h : Nat, 0 < 2 ^ h := by
  intro h; induction h with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; omega

private lemma lt_two_pow_succ_of_lt {h i : Nat} (hi : i < 2 ^ h) : i < 2 ^ (h + 1) := by
  have := two_pow_succ h; omega

private lemma add_pow_lt {h i : Nat} (hi : i < 2 ^ h) : i + 2 ^ h < 2 ^ (h + 1) := by
  have := two_pow_succ h; omega

private lemma sub_lt_two_pow {h i : Nat}
    (hge : 2 ^ h ≤ i) (hlt : i < 2 ^ (h + 1)) : i - 2 ^ h < 2 ^ h := by
  have := two_pow_succ h; omega

/-! ### Normal.left / right / hne projections -/

/-- Extract left-child normality from a normal branch. -/
theorem Normal.left {h : Nat} {l r : Page h} :
    Normal (Page.branch l r) → Normal l := fun hn =>
  match hn with | .branch hl _ _ => hl

/-- Extract right-child normality from a normal branch. -/
theorem Normal.right {h : Nat} {l r : Page h} :
    Normal (Page.branch l r) → Normal r := fun hn =>
  match hn with | .branch _ hr _ => hr

/-- Extract the distinctness witness from a normal branch. -/
theorem Normal.hne {h : Nat} {l r : Page h} :
    Normal (Page.branch l r) →
    ¬ ∃ b : UInt8, l = Page.uniform b ∧ r = Page.uniform b := fun hn =>
  match hn with | .branch _ _ hne => hne

/-! ### mkBranch preserves Normal -/

/-- `mkBranch l r` is normal whenever `l` and `r` are. -/
theorem mkBranch_normal {h : Nat} {l r : Page h}
    (hl : Normal l) (hr : Normal r) : Normal (Page.mkBranch l r) := by
  -- Perform case analysis FIRST so that the simp equation lemma for mkBranch
  -- can see concrete constructors and reduce to the right arm immediately.
  -- Using simp only *after* cases avoids fresh-name issues that unfold creates.
  cases l with
  | uniform bl =>
    cases r with
    | uniform br =>
      -- simp only [Page.mkBranch] reduces to: if bl == br then .uniform bl else .branch …
      -- cases hb then substitutes false/true into the goal, reducing the if-expression:
      --   false arm → .branch (.uniform bl) (.uniform br)  (fully reduced)
      --   true  arm → ite True (.uniform bl) …             (needs ite_true)
      simp only [Page.mkBranch]
      cases hb : (bl == br)
      · -- goal is already Normal (.branch (.uniform bl) (.uniform br))
        apply Normal.branch (Normal.uniform bl) (Normal.uniform br)
        intro ⟨b, hbl, hbr⟩
        simp only [Page.uniform.injEq] at hbl hbr
        rw [hbl, hbr] at hb; simp at hb
      · -- goal is Normal (ite True (.uniform bl) …); ite_true finishes it
        simp only [ite_true]
        exact Normal.uniform bl
    | branch _ _ =>
      -- .uniform bl vs .branch _ _ — mkBranch reduces to branch; wrap in Normal.branch.
      simp only [Page.mkBranch]
      exact Normal.branch (Normal.uniform bl) hr
        (fun ⟨_, _, hbr⟩ => by simp at hbr)
  | branch _ _ =>
    -- .branch _ _ vs anything — mkBranch reduces to branch; wrap in Normal.branch.
    simp only [Page.mkBranch]
    exact Normal.branch hl hr
      (fun ⟨_, hbl, _⟩ => by simp at hbl)

/-! ### Semantic preservation -/

/-- `mkBranch` reads identically to the equivalent `branch`. -/
private lemma mkBranch_read_eq {h : Nat} (l r : Page h) (i : Nat) :
    (Page.mkBranch l r).read i = (Page.branch l r).read i := by
  cases l with
  | uniform bl =>
    cases r with
    | uniform br =>
      simp only [Page.mkBranch]
      cases hb : (bl == br)
      · -- false: goal already reduced to rfl after cases hb
        rfl
      · -- true: substitute bl = br, then read on both sides simplifies to bl
        have hblbr : bl = br := eq_of_beq hb
        subst hblbr; simp [Page.read]
    | branch _ _ => rfl
  | branch _ _ => rfl

/-- Normalization preserves every byte read. -/
theorem normalize_read : ∀ {h : Nat} (p : Page h) (i : Nat),
    (normalize p).read i = p.read i := by
  intro h
  induction h with
  | zero =>
    intro p i; cases p with | uniform b => rfl
  | succ h ih =>
    intro p i
    cases p with
    | uniform b => rfl
    | branch l r =>
      simp only [normalize]
      rw [mkBranch_read_eq]
      simp only [Page.read]
      by_cases hlt : i < 2 ^ h
      · simp only [ite_eq_left hlt]; exact ih l i
      · simp only [ite_eq_right hlt]; exact ih r (i - 2 ^ h)

/-! ### Normalization result is Normal -/

/-- `normalize p` satisfies `Normal`. -/
theorem normalize_normal : ∀ {h : Nat} (p : Page h), Normal (normalize p) := by
  intro h
  induction h with
  | zero =>
    intro p; cases p with | uniform b => exact Normal.uniform b
  | succ h ih =>
    intro p
    cases p with
    | uniform b => exact Normal.uniform b
    | branch l r =>
      simp only [normalize]
      exact mkBranch_normal (ih l) (ih r)

/-! ### normalize fixes Normal pages -/

/-- If `hne` holds, `mkBranch l r` does not collapse and equals `branch l r`. -/
private lemma mkBranch_eq_branch {h : Nat} {l r : Page h}
    (hne : ¬ ∃ b : UInt8, l = Page.uniform b ∧ r = Page.uniform b) :
    Page.mkBranch l r = Page.branch l r := by
  -- Cases first so simp only [Page.mkBranch] sees concrete constructors.
  cases l with
  | uniform bl =>
    cases r with
    | uniform br =>
      simp only [Page.mkBranch]
      cases hb : (bl == br)
      · -- false: goal already reduced to rfl after cases hb
        rfl
      · -- true: hne is contradicted (both children are the same uniform)
        exact absurd ⟨bl, rfl, by rw [eq_of_beq hb]⟩ hne
    | branch _ _ => simp only [Page.mkBranch]
  | branch _ _ => simp only [Page.mkBranch]

/-- `normalize` is the identity on pages that already satisfy `Normal`. -/
theorem normalize_fixes_normal : ∀ {h : Nat} {p : Page h},
    Normal p → normalize p = p := by
  intro h p hn
  induction hn with
  | uniform b => rfl
  | branch hl hr hne ihl ihr =>
    simp only [normalize, ihl, ihr]
    exact mkBranch_eq_branch hne

/-! ### Idempotency -/

/-- `normalize` is idempotent: normalizing a normal page is a no-op. -/
theorem normalize_idem {h : Nat} (p : Page h) :
    normalize (normalize p) = normalize p :=
  normalize_fixes_normal (normalize_normal p)

/-! ### Canonical-form uniqueness -/

/-- Two `Normal` pages at the same height with identical in-bounds reads
are structurally equal. -/
theorem normal_uniq : ∀ {h : Nat} (p q : Page h),
    Normal p → Normal q →
    (∀ i, i < 2 ^ h → p.read i = q.read i) → p = q := by
  intro h
  induction h with
  | zero =>
    intro p q _ _ hreads
    cases p with | uniform bp =>
    cases q with | uniform bq =>
    have hbp : bp = bq := by
      have h0 := hreads 0 (by decide)
      simpa [Page.read] using h0
    subst hbp; rfl
  | succ h ih =>
    intro p q hp hq hreads
    cases p with
    | uniform bp =>
      cases q with
      | uniform bq =>
        have hbp : bp = bq := by
          have h0 := hreads 0 (two_pow_pos (h + 1))
          simpa [Page.read] using h0
        subst hbp; rfl
      | branch ql qr =>
        exfalso
        have hql : Normal ql := hq.left
        have hqr : Normal qr := hq.right
        have ql_eq : ql = Page.uniform bp := by
          apply ih ql (.uniform bp) hql (Normal.uniform bp)
          intro i hi
          have h1 := hreads i (lt_two_pow_succ_of_lt hi)
          simp only [Page.read, ite_eq_left hi] at h1
          simpa [Page.read] using h1.symm
        have qr_eq : qr = Page.uniform bp := by
          apply ih qr (.uniform bp) hqr (Normal.uniform bp)
          intro i hi
          have h1 := hreads (i + 2 ^ h) (add_pow_lt hi)
          simp only [Page.read, ite_eq_right (show ¬ (i + 2 ^ h < 2 ^ h) by omega),
                     Nat.add_sub_cancel] at h1
          simpa [Page.read] using h1.symm
        exact hq.hne ⟨bp, ql_eq, qr_eq⟩
    | branch pl pr =>
      cases q with
      | uniform bq =>
        exfalso
        have hpl : Normal pl := hp.left
        have hpr : Normal pr := hp.right
        have pl_eq : pl = Page.uniform bq := by
          apply ih pl (.uniform bq) hpl (Normal.uniform bq)
          intro i hi
          have h1 := hreads i (lt_two_pow_succ_of_lt hi)
          simp only [Page.read, ite_eq_left hi] at h1
          simpa [Page.read] using h1
        have pr_eq : pr = Page.uniform bq := by
          apply ih pr (.uniform bq) hpr (Normal.uniform bq)
          intro i hi
          have h1 := hreads (i + 2 ^ h) (add_pow_lt hi)
          simp only [Page.read, ite_eq_right (show ¬ (i + 2 ^ h < 2 ^ h) by omega),
                     Nat.add_sub_cancel] at h1
          simpa [Page.read] using h1
        exact hp.hne ⟨bq, pl_eq, pr_eq⟩
      | branch ql qr =>
        have pl_eq : pl = ql := by
          apply ih pl ql hp.left hq.left
          intro i hi
          have h1 := hreads i (lt_two_pow_succ_of_lt hi)
          simp only [Page.read, ite_eq_left hi] at h1
          exact h1
        have pr_eq : pr = qr := by
          apply ih pr qr hp.right hq.right
          intro i hi
          have h1 := hreads (i + 2 ^ h) (add_pow_lt hi)
          simp only [Page.read, ite_eq_right (show ¬ (i + 2 ^ h < 2 ^ h) by omega),
                     Nat.add_sub_cancel] at h1
          exact h1
        subst pl_eq; subst pr_eq; rfl

/-! ### Uniform-vs-branch impossibility -/

/-- A `Normal` branch page cannot have all bytes equal to a constant. -/
theorem uniform_ne_branch {h : Nat} {l r : Page h}
    (hn : Normal (Page.branch l r)) (b : UInt8)
    (hreads : ∀ i, i < 2 ^ (h + 1) → (Page.branch l r).read i = b) : False := by
  have heq : @Page.branch h l r = Page.uniform b :=
    normal_uniq (.branch l r) (.uniform b) hn (Normal.uniform b)
      (fun i hi => by rw [hreads i hi]; simp [Page.read])
  simp at heq

/-! ### Extensional equality iff canonical equality -/

/-- `normalize p = normalize q` iff `p` and `q` agree on every in-bounds read. -/
theorem normalize_eq_iff {h : Nat} (p q : Page h) :
    normalize p = normalize q ↔
    ∀ i, i < 2 ^ h → p.read i = q.read i := by
  constructor
  · intro heq i _
    rw [← normalize_read p i, ← normalize_read q i, heq]
  · intro hreads
    -- Goal: normalize p = normalize q
    -- Use normal_uniq: takes (p q : Page h) first, then normality proofs
    apply normal_uniq _ _ (normalize_normal p) (normalize_normal q)
    intro i hi
    rw [normalize_read, normalize_read]
    exact hreads i hi

/-! ### update preserves Normal -/

/-- `Page.update` preserves `Normal` when the input is normal. -/
theorem update_normal : ∀ {h : Nat} {p : Page h}, Normal p →
    ∀ (i : Nat) (v : UInt8), Normal (p.update i v) := by
  intro h
  induction h with
  | zero =>
    intro p _ i v
    cases p with | uniform _ => exact Normal.uniform v
  | succ h ih =>
    intro p hp i v
    cases p with
    | uniform b =>
      simp only [Page.update]
      by_cases hlt : i < 2 ^ h
      · simp only [ite_eq_left hlt]
        exact mkBranch_normal (ih (Normal.uniform b) i v) (Normal.uniform b)
      · simp only [ite_eq_right hlt]
        exact mkBranch_normal (Normal.uniform b) (ih (Normal.uniform b) (i - 2 ^ h) v)
    | branch l r =>
      simp only [Page.update]
      by_cases hlt : i < 2 ^ h
      · simp only [ite_eq_left hlt]
        exact mkBranch_normal (ih hp.left i v) hp.right
      · simp only [ite_eq_right hlt]
        exact mkBranch_normal hp.left (ih hp.right (i - 2 ^ h) v)

end Silmaril.Proofs.Machine.Page
