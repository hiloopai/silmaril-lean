module

public import Silmaril.Wasm.Wax.Full.Conditions.Defs

@[expose] public section

/-! # Proofs: configuration regions decide every atom

Proofs of `Silmaril.Wasm.Wax.Full.Conditions.Thms`. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Conditions

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Conditions

/-- The lexicographic order `compareVersion` decides. -/
def LexLt (a b : Int × Int × Int) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ (a.2.1 < b.2.1 ∨ (a.2.1 = b.2.1 ∧ a.2.2 < b.2.2)))

theorem cmpInt (x y : Int) : compare x y = if x < y then .lt else if x = y then .eq else .gt := by
  simp only [compare, compareOfLessAndEq]

/-- `compareVersion` is the comparison of `LexLt`: exactly one case holds. -/
theorem compareVersion_cases (a b : Int × Int × Int) :
    (compareVersion a b = .lt ∧ LexLt a b) ∨ (compareVersion a b = .eq ∧ a = b) ∨
      (compareVersion a b = .gt ∧ LexLt b a) := by
  obtain ⟨a1, a2, a3⟩ := a; obtain ⟨b1, b2, b3⟩ := b
  simp only [compareVersion, LexLt, cmpInt, Ordering.then, Prod.mk.injEq]
  by_cases h1 : a1 < b1 <;> by_cases h1' : a1 = b1 <;> by_cases h2 : a2 < b2 <;>
    by_cases h2' : a2 = b2 <;> by_cases h3 : a3 < b3 <;> by_cases h3' : a3 = b3 <;>
    simp [h1, h1', h2, h2', h3, h3'] <;> omega

theorem lex_trans {a b c : Int × Int × Int} (h : LexLt a b) (h' : LexLt b c) : LexLt a c := by
  unfold LexLt at *; omega

theorem lex_irrefl (a : Int × Int × Int) : ¬ LexLt a a := by unfold LexLt; omega

theorem lex_asymm {a b : Int × Int × Int} (h : LexLt a b) : ¬ LexLt b a :=
  fun h' => lex_irrefl a (lex_trans h h')

theorem compareVersion_lt {a b : Int × Int × Int} : compareVersion a b = .lt ↔ LexLt a b := by
  constructor
  · intro h
    rcases compareVersion_cases a b with ⟨_, l⟩ | ⟨h', _⟩ | ⟨h', _⟩
    · exact l
    · rw [h'] at h; cases h
    · rw [h'] at h; cases h
  · intro l
    rcases compareVersion_cases a b with ⟨h', _⟩ | ⟨_, rfl⟩ | ⟨_, l'⟩
    · exact h'
    · exact absurd l (lex_irrefl _)
    · exact absurd l (lex_asymm l')

theorem compareVersion_gt {a b : Int × Int × Int} : compareVersion a b = .gt ↔ LexLt b a := by
  constructor
  · intro h
    rcases compareVersion_cases a b with ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, l⟩
    · rw [h'] at h; cases h
    · rw [h'] at h; cases h
    · exact l
  · intro l
    rcases compareVersion_cases a b with ⟨_, l'⟩ | ⟨_, rfl⟩ | ⟨h', _⟩
    · exact absurd l (lex_asymm l')
    · exact absurd l (lex_irrefl _)
    · exact h'

/-- A nonempty list has an element no other element is below. -/
theorem exists_minimal (l : List (Int × Int × Int)) (hne : l ≠ []) :
    ∃ m ∈ l, ∀ c ∈ l, ¬ LexLt c m := by
  induction l with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
    by_cases hxs : xs = []
    · subst hxs; exact ⟨x, by simp, fun c hc => by simp at hc; subst hc; exact lex_irrefl _⟩
    · obtain ⟨m, hm, hmin⟩ := ih hxs
      by_cases hx : LexLt x m
      · refine ⟨x, by simp, fun c hc => ?_⟩
        simp at hc
        rcases hc with rfl | hc
        · exact lex_irrefl _
        · exact fun h => hmin c hc (lex_trans h hx)
      · refine ⟨m, by simp [hm], fun c hc => ?_⟩
        simp at hc
        rcases hc with rfl | hc
        · exact hx
        · exact hmin c hc

/-- Every version value lies in a region of `versionRegions cs` that compares with every
constant as the value does. -/
theorem version_region_complete (cs : List (Int × Int × Int)) (v : Int × Int × Int) :
    ∃ r ∈ versionRegions cs, ∀ c ∈ cs, compareVersion v c = compareRegion r c := by
  by_cases hv : v ∈ cs
  · exact ⟨.at v, by simp [versionRegions, hv], fun c _ => rfl⟩
  · let S := cs.filter (fun c => compareVersion v c == .lt)
    by_cases hS : S = []
    · refine ⟨.above, by simp [versionRegions], fun c hc => ?_⟩
      simp only [compareRegion]
      rcases compareVersion_cases v c with ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩
      · have : c ∈ S := by simp [S, hc, h]
        rw [hS] at this; simp at this
      · exact absurd hc hv
      · exact h
    · obtain ⟨m, hmS, hmin⟩ := exists_minimal S hS
      have hm : m ∈ cs := (List.mem_filter.mp hmS).1
      have hvm : LexLt v m := compareVersion_lt.mp (by simpa using (List.mem_filter.mp hmS).2)
      refine ⟨.below m, by simp [versionRegions, hm], fun c hc => ?_⟩
      simp only [compareRegion]
      by_cases hmc : compareVersion m c = .gt
      · -- `c < m`: `c` is below `v`, else it would be in `S` below `m`.
        simp only [hmc, beq_self_eq_true, ite_true]
        have hcm : LexLt c m := compareVersion_gt.mp hmc
        rcases compareVersion_cases v c with ⟨h, l⟩ | ⟨_, rfl⟩ | ⟨h, _⟩
        · have : c ∈ S := by simp [S, hc, h]
          exact absurd hcm (hmin c this)
        · exact absurd hc hv
        · exact h
      · -- `m ≤ c`: `v < m ≤ c`.
        have hne : (compareVersion m c == .gt) = false := by
          cases h : compareVersion m c <;> simp_all
        simp only [hne, Bool.false_eq_true, ite_false]
        apply compareVersion_lt.mpr
        rcases compareVersion_cases m c with ⟨_, l⟩ | ⟨_, rfl⟩ | ⟨h, _⟩
        · exact lex_trans hvm l
        · exact hvm
        · exact absurd h hmc

/-- Every string value lies in a region of `stringRegions cs` that is equal to each
constant exactly when the value is. -/
theorem string_region_complete (cs : List (List UInt8)) (s : List UInt8) :
    ∃ r ∈ stringRegions cs, ∀ c ∈ cs, (r == some c) = (s == c) := by
  by_cases hs : s ∈ cs
  · exact ⟨some s, by simp [stringRegions, hs], fun c _ => by simp⟩
  · refine ⟨none, by simp [stringRegions], fun c hc => ?_⟩
    have : s ≠ c := fun h => hs (h ▸ hc)
    simp [this]

end Silmaril.Proofs.Wasm.Wax.Full.Conditions
