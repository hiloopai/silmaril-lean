module

public import Silmaril.Numeric.Superaccumulator.Overlap.Defs

public section

namespace Silmaril.Proofs.Numeric.Superaccumulator.Overlap

open Silmaril.Numeric.Superaccumulator.Overlap

theorem deposit_value (cs : List Int) (i : Nat) (l h : Int) (hi : i + 1 < cs.length) :
    value (deposit cs i l h) = value cs + radix ^ i * (l + radix * h) := by
  induction i generalizing cs with
  | zero =>
    match cs with
    | [] | [_] => simp at hi
    | a :: b :: cs => simp only [deposit, value, Int.pow_zero]; grind
  | succ i ih =>
    cases cs with
    | nil => simp at hi
    | cons c cs =>
      simp only [deposit, value, ih cs (by simp at hi; omega), Int.pow_succ]
      grind

theorem deposit_length (cs : List Int) (i : Nat) (l h : Int) :
    (deposit cs i l h).length = cs.length := by
  fun_induction deposit cs i l h <;> simp_all

theorem deposit_bounded {cs : List Int} {u v l h : Int} (i : Nat)
    (hc : bounded cs u) (hl : within l v) (hh : within h v) :
    bounded (deposit cs i l h) (u + v) := by
  have hv : 0 ≤ v := by unfold within at hl; omega
  have widen (x : Int) (hx : within x u) : within x (u + v) := by
    unfold within at *
    omega
  induction i generalizing cs with
  | zero =>
    match cs with
    | [] | [_] => exact fun x hx => widen x (hc x hx)
    | a :: b :: cs =>
      have ha := hc a (by simp)
      have hb := hc b (by simp)
      intro x hx
      simp only [deposit, List.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · unfold within at *; omega
      · unfold within at *; omega
      · exact widen x (hc x (by simp [hx]))
  | succ i ih =>
    cases cs with
    | nil => simp [bounded, deposit]
    | cons c cs =>
      intro x hx
      simp only [deposit, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact widen _ (hc _ (by simp))
      · exact ih (fun y hy => hc y (by simp [hy])) x hx

theorem sweep_length (cs : List Int) (k : Int) : (sweep cs k).length = cs.length := by
  fun_induction sweep cs k <;> simp_all

theorem sweep_value (cs : List Int) (k : Int) (hne : cs ≠ []) :
    value (sweep cs k) = value cs + k := by
  induction cs generalizing k with
  | nil => contradiction
  | cons c cs ih =>
    cases cs with
    | nil => simp [sweep, value]
    | cons d ds =>
      rw [sweep, value, ih _ (by simp)]
      simp only [value]
      unfold radix
      omega

private theorem normal_cons {c : Int} {cs : List Int}
    (hl : 0 ≤ c) (hu : c < radix) (hs : normal cs) : normal (c :: cs) := by
  cases cs with
  | nil => exact ⟨by unfold radix; omega, hu⟩
  | cons => exact ⟨hl, hu, hs⟩

/-- Peel off one Euclidean digit at a time; the residual fits the shorter interval. -/
theorem sweep_normal (cs : List Int) (k : Int)
    (hl : -(radix ^ cs.length) ≤ value cs + k) (hu : value cs + k < radix ^ cs.length) :
    normal (sweep cs k) := by
  induction cs generalizing k with
  | nil => trivial
  | cons c cs ih =>
    cases cs with
    | nil => simpa [normal, sweep, value, Int.pow_one] using And.intro hl hu
    | cons d ds =>
      rw [sweep]
      apply normal_cons (by unfold radix; omega) (by unfold radix; omega)
      rw [List.length_cons, Int.pow_succ, value] at hl hu
      apply ih <;> unfold radix at * <;> omega

theorem normal_bounded {cs : List Int} (hn : normal cs) : bounded cs radix := by
  induction cs with
  | nil => simp [bounded]
  | cons c cs ih =>
    cases cs with
    | nil => simpa [bounded, within] using And.intro hn.1 (Int.le_of_lt hn.2)
    | cons d ds =>
      have ht := ih hn.2.2
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · unfold normal at hn
        unfold within
        omega
      · exact ht x hx

/-- Reserve space for the incoming signed carry even at the last pending update. -/
theorem carry_step {p : Nat} {c k : Int}
    (hp : p ≤ budget) (hc : within c (room p)) (hk : within k (2 ^ 31)) :
    fits64 k ∧ fits64 (c + k) ∧ within ((c + k) / radix) (2 ^ 31) := by
  unfold budget room within radix fits64 at *
  omega

theorem sweep_safe {cs : List Int} {k : Int} {p : Nat}
    (hp : p ≤ budget) (hc : bounded cs (room p)) (hk : within k (2 ^ 31)) :
    sweepSafe cs k := by
  induction cs generalizing k with
  | nil => trivial
  | cons c cs ih =>
    obtain ⟨h₁, h₂, h₃⟩ := carry_step hp (hc c (by simp)) hk
    cases cs with
    | nil => exact ⟨h₁, h₂⟩
    | cons => exact ⟨h₁, h₂, ih (fun x hx => hc x (List.mem_cons_of_mem _ hx)) h₃⟩

end Silmaril.Proofs.Numeric.Superaccumulator.Overlap
