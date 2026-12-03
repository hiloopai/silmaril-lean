module

public import Silmaril.Prelude.PossibleString.Runs.Defs
import Silmaril.Prelude.PossibleString.Interval.Thms
import Init.Omega

/-! Proofs for `Silmaril.Prelude.PossibleString.Runs.Thms`. -/

public section

namespace Silmaril.Proofs.Prelude.PossibleString.Runs

open Silmaril.PossibleString Silmaril.PossibleString.Runs

theorem covers_nil (x : Nat) : ¬ Covers [] x := by
  simp [Covers]

theorem covers_cons {r : Interval} {rs : List Interval} {x : Nat} :
    Covers (r :: rs) x ↔ x ∈ r ∨ Covers rs x := by
  simp [Covers]

theorem covers_append {rs ss : List Interval} {x : Nat} :
    Covers (rs ++ ss) x ↔ Covers rs x ∨ Covers ss x := by
  simp only [Covers, List.mem_append]
  constructor
  · rintro ⟨r, hr | hr, hx⟩
    · exact .inl ⟨r, hr, hx⟩
    · exact .inr ⟨r, hr, hx⟩
  · rintro (⟨r, hr, hx⟩ | ⟨r, hr, hx⟩)
    · exact ⟨r, .inl hr, hx⟩
    · exact ⟨r, .inr hr, hx⟩

theorem mem_toFinset {runs : List Interval} {x : Nat} : x ∈ toFinset runs ↔ Covers runs x := by
  induction runs with
  | nil => simp [toFinset, covers_nil]
  | cons r rs ih => simp [toFinset, ih, covers_cons]

/-! ## Canonical run lists -/

theorem canonical_cons_imp {r : Interval} {rs : List Interval} (h : Canonical (r :: rs)) :
    r.Nonempty ∧ Canonical rs ∧ ∀ x, Covers rs x → r.hi < x := by
  induction rs generalizing r with
  | nil => exact ⟨h, trivial, fun x hx => absurd hx (covers_nil x)⟩
  | cons s ss ih =>
    obtain ⟨hr, hrs, hs⟩ := h
    obtain ⟨hsne, -, hss⟩ := ih hs
    refine ⟨hr, hs, fun x hx => ?_⟩
    rcases covers_cons.mp hx with hx | hx
    · exact lt_of_lt_of_le hrs hx.1
    · have := hss x hx
      change s.lo < s.hi at hsne
      omega

theorem canonical_cons_iff {r : Interval} {rs : List Interval} :
    Canonical (r :: rs) ↔ r.Nonempty ∧ Canonical rs ∧ ∀ x, Covers rs x → r.hi < x := by
  refine ⟨canonical_cons_imp, ?_⟩
  rintro ⟨hr, hrs, hgap⟩
  cases rs with
  | nil => exact hr
  | cons s ss =>
    have hs := (canonical_cons_imp hrs).1
    exact ⟨hr, hgap s.lo (covers_cons.mpr (.inl ⟨le_rfl, hs⟩)), hrs⟩

/-- The first run of a canonical list starts at its least covered point. -/
theorem lo_le_of_covers {r : Interval} {rs : List Interval} (h : Canonical (r :: rs)) {x : Nat}
    (hx : Covers (r :: rs) x) : r.lo ≤ x := by
  obtain ⟨hr, -, hgap⟩ := canonical_cons_imp h
  rcases covers_cons.mp hx with hx | hx
  · exact hx.1
  · have := hgap x hx
    change r.lo < r.hi at hr
    omega

theorem nonempty_of_mem {runs : List Interval} (h : Canonical runs) {r : Interval}
    (hr : r ∈ runs) : r.Nonempty := by
  induction runs with
  | nil => cases hr
  | cons s ss ih =>
    obtain ⟨hs, hss, -⟩ := canonical_cons_imp h
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hs
    · exact ih hss hr

theorem canonical_pairwise {runs : List Interval} (h : Canonical runs) :
    runs.Pairwise (fun a b => a.hi < b.lo) := by
  induction runs with
  | nil => exact .nil
  | cons r rs ih =>
    obtain ⟨-, hrs, hgap⟩ := canonical_cons_imp h
    refine List.Pairwise.cons (fun b hb => ?_) (ih hrs)
    exact hgap b.lo ⟨b, hb, le_rfl, nonempty_of_mem hrs hb⟩

theorem canonical_append_iff {rs ss : List Interval} :
    Canonical (rs ++ ss) ↔
      Canonical rs ∧ Canonical ss ∧ ∀ x y, Covers rs x → Covers ss y → x + 1 < y := by
  induction rs with
  | nil => simp [Canonical, covers_nil]
  | cons r rs ih =>
    rw [List.cons_append, canonical_cons_iff, canonical_cons_iff, ih]
    constructor
    · rintro ⟨hr, ⟨hrs, hss, hsep⟩, hgap⟩
      refine ⟨⟨hr, hrs, fun x hx => hgap x (covers_append.mpr (.inl hx))⟩, hss, ?_⟩
      intro x y hx hy
      rcases covers_cons.mp hx with hx | hx
      · have := hgap y (covers_append.mpr (.inr hy))
        have := hx.2
        omega
      · exact hsep x y hx hy
    · rintro ⟨⟨hr, hrs, hgap⟩, hss, hsep⟩
      refine ⟨hr, ⟨hrs, hss, fun x y hx hy => hsep x y (covers_cons.mpr (.inr hx)) hy⟩, ?_⟩
      intro x hx
      rcases covers_append.mp hx with hx | hx
      · exact hgap x hx
      · have hlast : r.hi - 1 ∈ r := by
          change r.lo < r.hi at hr
          change r.lo ≤ r.hi - 1 ∧ r.hi - 1 < r.hi
          omega
        have := hsep _ x (covers_cons.mpr (.inl hlast)) hx
        omega

/-- **Uniqueness**: canonical run lists covering the same points are equal. -/
theorem eq_of_covers_iff {rs ss : List Interval} (hrs : Canonical rs) (hss : Canonical ss)
    (h : ∀ x, Covers rs x ↔ Covers ss x) : rs = ss := by
  induction rs generalizing ss with
  | nil =>
    cases ss with
    | nil => rfl
    | cons s ss =>
      have hs := (canonical_cons_imp hss).1
      exact absurd ((h s.lo).mpr (covers_cons.mpr (.inl ⟨le_rfl, hs⟩))) (covers_nil _)
  | cons r rs ih =>
    cases ss with
    | nil =>
      have hr := (canonical_cons_imp hrs).1
      exact absurd ((h r.lo).mp (covers_cons.mpr (.inl ⟨le_rfl, hr⟩))) (covers_nil _)
    | cons s ss =>
      obtain ⟨hr, hrs', hrgap⟩ := canonical_cons_imp hrs
      obtain ⟨hs, hss', hsgap⟩ := canonical_cons_imp hss
      change r.lo < r.hi at hr
      change s.lo < s.hi at hs
      have hlo₁ := lo_le_of_covers hss ((h r.lo).mp (covers_cons.mpr (.inl ⟨le_rfl, hr⟩)))
      have hlo₂ := lo_le_of_covers hrs ((h s.lo).mpr (covers_cons.mpr (.inl ⟨le_rfl, hs⟩)))
      have hhi₁ : ¬ r.hi < s.hi := by
        intro hlt
        rcases covers_cons.mp ((h r.hi).mpr (covers_cons.mpr (.inl ⟨by omega, hlt⟩))) with
          hx | hx
        · exact absurd hx.2 (lt_irrefl _)
        · exact absurd (hrgap _ hx) (lt_irrefl _)
      have hhi₂ : ¬ s.hi < r.hi := by
        intro hlt
        rcases covers_cons.mp ((h s.hi).mp (covers_cons.mpr (.inl ⟨by omega, hlt⟩))) with
          hx | hx
        · exact absurd hx.2 (lt_irrefl _)
        · exact absurd (hsgap _ hx) (lt_irrefl _)
      have htail : ∀ x, Covers rs x ↔ Covers ss x := by
        intro x
        constructor
        · intro hx
          have hgt := hrgap x hx
          rcases covers_cons.mp ((h x).mp (covers_cons.mpr (.inr hx))) with hy | hy
          · have := hy.2
            omega
          · exact hy
        · intro hx
          have hgt := hsgap x hx
          rcases covers_cons.mp ((h x).mpr (covers_cons.mpr (.inr hx))) with hy | hy
          · have := hy.2
            omega
          · exact hy
      obtain ⟨rlo, rhi⟩ := r
      obtain ⟨slo, shi⟩ := s
      simp only at hlo₁ hlo₂ hhi₁ hhi₂
      rw [ih hrs' hss' htail, show rlo = slo by omega, show rhi = shi by omega]

/-! ## Runs of a sorted list of points -/

theorem covers_pushPoint {x : Nat} {runs : List Interval} (h : Canonical runs) {y : Nat} :
    Covers (pushPoint x runs) y ↔ y = x ∨ Covers runs y := by
  cases runs with
  | nil =>
    simp only [pushPoint, covers_cons, covers_nil, or_false, Interval.mem_mk]
    omega
  | cons r rs =>
    have hr := (canonical_cons_imp h).1
    change r.lo < r.hi at hr
    rw [pushPoint]
    split_ifs with hx
    · rw [covers_cons, covers_cons, ← or_assoc]
      refine or_congr_left ?_
      simp only [Interval.mem_iff]
      omega
    · rw [covers_cons]
      refine or_congr_left ?_
      simp only [Interval.mem_mk]
      omega

theorem canonical_pushPoint {x : Nat} {runs : List Interval} (h : Canonical runs)
    (hlt : ∀ y, Covers runs y → x < y) : Canonical (pushPoint x runs) := by
  cases runs with
  | nil => exact Nat.lt_succ_self x
  | cons r rs =>
    obtain ⟨hr, hrs, hgap⟩ := canonical_cons_imp h
    change r.lo < r.hi at hr
    have hxr := hlt r.lo (covers_cons.mpr (.inl ⟨le_rfl, hr⟩))
    rw [pushPoint]
    split_ifs with hx
    · exact canonical_cons_iff.mpr ⟨show x < r.hi by omega, hrs, hgap⟩
    · refine canonical_cons_iff.mpr ⟨Nat.lt_succ_self x, h, fun y hy => ?_⟩
      have := lo_le_of_covers h hy
      change x + 1 < y
      omega

theorem ofSorted_spec {points : List Nat} (h : points.Pairwise (· < ·)) :
    Canonical (ofSorted points) ∧ ∀ y, Covers (ofSorted points) y ↔ y ∈ points := by
  induction points with
  | nil => exact ⟨trivial, fun y => by simp [ofSorted, covers_nil]⟩
  | cons x xs ih =>
    obtain ⟨hlt, hxs⟩ := List.pairwise_cons.mp h
    obtain ⟨hcan, hcov⟩ := ih hxs
    change Canonical (pushPoint x (ofSorted xs)) ∧
      ∀ y, Covers (pushPoint x (ofSorted xs)) y ↔ y ∈ x :: xs
    refine ⟨canonical_pushPoint hcan fun y hy => hlt y ((hcov y).mp hy), fun y => ?_⟩
    rw [covers_pushPoint hcan, hcov, List.mem_cons]

theorem canonical_ofFinset (s : Finset Nat) : Canonical (ofFinset s) :=
  (ofSorted_spec (Finset.sortedLT_sort s).pairwise).1

theorem covers_ofFinset {s : Finset Nat} {x : Nat} : Covers (ofFinset s) x ↔ x ∈ s := by
  rw [ofFinset, (ofSorted_spec (Finset.sortedLT_sort s).pairwise).2, Finset.mem_sort]

/-! ## Adding intervals -/

theorem covers_add {i : Interval} {runs : List Interval} {x : Nat} :
    Covers (add i runs) x ↔ x ∈ i ∨ Covers runs x := by
  induction runs generalizing i with
  | nil =>
    rw [add]
    split_ifs with hi
    · simp [covers_cons, covers_nil]
    · simp only [covers_nil, or_false, false_iff]
      intro hx
      exact hi (lt_of_le_of_lt hx.1 hx.2)
  | cons r rs ih =>
    by_cases hi : i.Nonempty
    · by_cases h₁ : i.hi < r.lo
      · rw [add]
        simp only [hi, h₁, not_true_eq_false, ↓reduceIte]
        exact covers_cons
      by_cases h₂ : r.hi < i.lo
      · rw [add]
        simp only [hi, h₁, h₂, not_true_eq_false, ↓reduceIte, covers_cons, ih]
        tauto
      · rw [add]
        simp only [hi, h₁, h₂, not_true_eq_false, ↓reduceIte, ih, covers_cons, ← or_assoc]
        refine or_congr_left ?_
        have hi' : i.lo < i.hi := hi
        simp only [Interval.mem_iff]
        omega
    · rw [add]
      simp only [hi, not_false_eq_true, ↓reduceIte, iff_or_self]
      intro hx
      exact absurd (lt_of_le_of_lt hx.1 hx.2) hi

theorem canonical_add {i : Interval} {runs : List Interval} (h : Canonical runs) :
    Canonical (add i runs) := by
  induction runs generalizing i with
  | nil =>
    unfold add
    split
    · assumption
    · trivial
  | cons r rs ih =>
    obtain ⟨hr, hrs, hgap⟩ := canonical_cons_imp h
    unfold add
    split
    · exact h
    split
    · rename_i hi hlt
      exact canonical_cons_iff.mpr ⟨of_not_not hi, h, fun x hx => by
        have := lo_le_of_covers h hx
        omega⟩
    split
    · rename_i _ _ hlt
      refine canonical_cons_iff.mpr ⟨hr, ih hrs, fun x hx => ?_⟩
      rcases covers_add.mp hx with hx | hx
      · exact lt_of_lt_of_le hlt hx.1
      · exact hgap x hx
    · exact ih hrs

theorem normalize_spec (family : List Interval) :
    Canonical (normalize family) ∧ ∀ x, Covers (normalize family) x ↔ Covers family x := by
  induction family with
  | nil => exact ⟨trivial, fun x => Iff.rfl⟩
  | cons i is ih =>
    change Canonical (add i (normalize is)) ∧
      ∀ x, Covers (add i (normalize is)) x ↔ Covers (i :: is) x
    exact ⟨canonical_add ih.1, fun x => by rw [covers_add, ih.2, covers_cons]⟩

theorem normalize_eq_normalize_iff {family family' : List Interval} :
    normalize family = normalize family' ↔ ∀ x, Covers family x ↔ Covers family' x := by
  constructor
  · intro e x
    rw [← (normalize_spec family).2, e, (normalize_spec family').2]
  · intro h
    refine eq_of_covers_iff (normalize_spec family).1 (normalize_spec family').1 fun x => ?_
    rw [(normalize_spec family).2, (normalize_spec family').2, h]

theorem covers_append_adjacent {rs ss : List Interval} {a b : Interval} (ha : a.lo ≤ a.hi)
    (hb : b.lo ≤ b.hi) (hab : a.hi = b.lo) {x : Nat} :
    Covers (rs ++ a :: b :: ss) x ↔ Covers (rs ++ ⟨a.lo, b.hi⟩ :: ss) x := by
  simp only [covers_append, covers_cons]
  refine or_congr_right ?_
  rw [← or_assoc]
  refine or_congr_left ?_
  simp only [Interval.mem_iff]
  omega

end Silmaril.Proofs.Prelude.PossibleString.Runs
