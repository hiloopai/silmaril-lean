module

public import Silmaril.Numeric.Approx.Integer.Defs
import Silmaril.Numeric.Approx.Core.Thms

public section

namespace Silmaril.Proofs.Numeric.Approx.Integer

open Silmaril.Numeric.Approx

variable {p : ℕ → Prop}

theorem run_finite (r : ℕ) :
    IntRun p r ↔ (∀ k ≤ r, p k) ∧ ¬ p (r + 1) := by
  constructor
  · intro h
    have hall := (h r).mpr le_rfl
    refine ⟨hall, fun hn => ?_⟩
    have he := (h (r + 1)).mp (fun k hk => by
      by_cases hkr : k ≤ r
      · exact hall k hkr
      · simpa [show k = r + 1 by omega] using hn)
    exact Nat.not_succ_le_self r (WithTop.coe_le_coe.mp he)
  · rintro ⟨hall, hn⟩ n
    rw [Nat.cast_le]
    exact ⟨fun h => le_of_not_gt (fun hr => hn (h _ hr)),
      fun h k hk => hall k (hk.trans h)⟩

theorem run_exists (h : p 0) : ∃ r, IntRun p r := by
  classical
  by_cases hg : ∃ k, ¬ p k
  · have hn := Nat.find_spec hg
    have hp : 0 < Nat.find hg := Nat.pos_of_ne_zero (fun he => hn (he.symm ▸ h))
    refine ⟨↑(Nat.find hg - 1), (run_finite _).mpr ⟨?_, ?_⟩⟩
    · exact fun k hk => not_not.mp (Nat.find_min hg (by omega))
    · simpa [Nat.sub_add_cancel hp] using hn
  · push Not at hg
    exact ⟨⊤, fun _ => ⟨fun _ => le_top, fun _ k _ => hg k⟩⟩

theorem run_unique {r s : WithTop ℕ} (h : IntRun p r) (g : IntRun p s) : r = s := by
  have aux (r s : WithTop ℕ) (h : IntRun p r) (g : IntRun p s) : r ≤ s := by
    induction r using WithTop.recTopCoe with
    | coe k => exact (g k).mp ((h k).mpr le_rfl)
    | top =>
      induction s using WithTop.recTopCoe with
      | top => exact le_rfl
      | coe k =>
        exact ((run_finite k).mp g).2 ((h (k + 1)).mpr le_top _ le_rfl) |>.elim
  exact le_antisymm (aux r s h g) (aux s r g h)

variable {α : Type*} [GeneralView α] {c : ℤ → Option α}

theorem collisionFree_iff (a : ℤ) :
    CollisionFree c a ↔ (∃ r : ℝ, observeInt c a = some (Value.finite r)) ∧
      ∀ b, ¬ IntCollision c a b := by
  constructor
  · rintro ⟨ha, h⟩
    refine ⟨ha, ?_⟩
    rintro b ⟨hne, r, hr, hs⟩
    exact hne (h b (hs.trans hr.symm)).symm
  · rintro ⟨⟨r, hr⟩, h⟩
    refine ⟨⟨r, hr⟩, fun b he => ?_⟩
    by_contra hn
    exact h b ⟨Ne.symm hn, r, hr, he.trans hr⟩

theorem checked_collisionFree (h : ∀ b, c b ≠ none → RoundTrips c b) (a : ℤ) :
    CollisionFree c a ↔ c a ≠ none := by
  constructor
  · rintro ⟨⟨r, hr⟩, _⟩ he
    simp [observeInt, he] at hr
  · intro ha
    refine ⟨⟨a, h a ha⟩, fun b he => ?_⟩
    have hb : c b ≠ none := by
      intro hn
      have := he.trans (h a ha)
      simp [observeInt, hn] at this
    simpa using (h b hb).symm.trans (he.trans (h a ha))

end Silmaril.Proofs.Numeric.Approx.Integer
