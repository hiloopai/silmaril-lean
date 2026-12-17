module

import Silmaril.SSA.EqualCeiling.Thms
import Silmaril.SSA.CoherentUnion.Example.Thms
import Silmaril.SSA.KrishnaswamiRunEffects.Thread.EffREnd.Thms

/-! **Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/total-runs.md` §4 (O1)(c)
at `95e9c8ce9ffb4a0ef2b90529e09df2e79f50fad2`. Independent tests of
common-ceiling amalgamation on SC runs. See `NOTICES/KrishnaswamiSSA`. -/

namespace SSA.Pool.EqualCeiling

open Designated Designated.Ref Designated.SC Designated.SC.Std Nom SepAlg TotalBounds Example
open CoherentUnion.Example (T K R cycle subject_den)
open scoped Pointwise ProdAlg

local instance : SepAlg (Part ℕ (Heap ℕ) T.Fml) := NomSepAlg.toSepAlg ℕ

-- Two distinct addresses, two distinct levels, one ceiling, one region and one post.
private theorem region (s : Finset ℕ) :
    let c := (n1L (𝔸 := ℕ)).den (((), 8), 7)
    let P := post 3 1 7 8
    Uniform P s c {guarded 3 1 7 8} ∧ Uniform P s c {half 3 1 7} ∧
      Pointwise P s c (P ()) ∧ ¬ Uniform P s c (P ()) := by
  rw [subject_den]
  exact counterexample (by decide) (by norm_num) s

-- An unbounded ceiling does not remove the lockset restriction either.
private theorem unbounded {ℓ k : ℕ} (ne : ℓ ≠ k) (s : Finset ℕ) :
    let P := post ⊤ 0 ℓ k
    Pointwise P s (cycle ℓ) (P ()) ∧ ¬ Uniform P s (cycle ℓ) (P ()) :=
  (counterexample ne (WithTop.coe_lt_top 0) s).2.2

-- The obligations are inhabited and every admitted lockset equals the actual held levels.
private theorem admitted {m : WithTop ℕ} {n ℓ k : ℕ} (ne : ℓ ≠ k) (D : Finset ℕ) :
    (guarded m n ℓ k).2.Allows m {0} ∧ (half m n ℓ).2.Allows m ∅ ∧
    ∀ q ∈ post m n ℓ k (), HasStart (model ℕ).sig ((model ℕ).lab K) T.sem D q.1 ∧
      ∀ m' O, q.2.Allows m' O →
        m' = m ∧ HeldInv T.lvl q.1 O ∧ heldLevels T.lvl q.1 = (↑O : Set ℕ) := by
  refine ⟨Obs.allows_self .., Obs.allows_self .., fun q mem => ?_⟩
  obtain ⟨⟨O, token, inv, exactLevels⟩, fit⟩ := entries ne D mem
  refine ⟨fit, fun m' O' ha => ?_⟩
  rw [token] at ha
  obtain ⟨rfl, rfl⟩ := Obs.allows_obs.mp ha
  exact ⟨rfl, inv, exactLevels⟩

-- The observer in the blocking test holds only the target lock.
private theorem observer {ℓ k : ℕ} (ne : ℓ ≠ k) (n : ℕ) :
    let g := cell2 (Heap ℕ) k (LCell.full false R) ℓ (halfCell true (target n))
    HeldInv T.lvl g {n} ∧ heldLevels T.lvl g = {n} :=
  one_held ne.symm rfl rfl

-- Fixing the reservation first and even allowing every return cannot help.
private theorem fixed {ℓ k : ℕ} (ne : ℓ ≠ k) (D : Finset ℕ) (key : ℓ ∈ D) :
    let P : PostL T K := fun _ => Set.univ
    Bounds P D (cycle ℓ) (Tree.ret ()) (guarded 3 1 ℓ k) ∧
      Bounds P D (cycle ℓ) (cycle ℓ) (half 3 1 ℓ) ∧
      ¬ ∃ b, Bounds P D (cycle ℓ) b (guarded 3 1 ℓ k) ∧ Bounds P D (cycle ℓ) b (half 3 1 ℓ) := by
  refine ⟨guarded_bound ne key trivial, half_bound (by norm_num) key trivial, ?_⟩
  rintro ⟨b, both⟩
  exact no_common ne 3 _ D b both

-- Positive control. Raise the held lock to level 2, update its token
-- and post, and keep the target at level 1 and the ceiling at 3.
private theorem higher {ℓ k : ℕ} (ne : ℓ ≠ k) (s : Finset ℕ) :
    let q : LPart ℕ (Heap ℕ) T.Fml :=
      (cell2 (Heap ℕ) ℓ (LCell.full false (target 1)) k (LCell.full true (target 2)), .obs 3 {2})
    let P : PostL T K := fun _ => {q} ∪ {half 3 1 ℓ}
    HeldInv T.lvl q.1 {2} ∧ HasStart (model ℕ).sig ((model ℕ).lab K) T.sem s q.1 ∧
      Uniform P s (cycle ℓ) (P ()) := by
  intro q P
  obtain ⟨_, sub, st⟩ := still_start (X := (model ℕ).lab K) ℓ k (target 1) (target 2) ℓ q.1 emp s
  have fit := fits_whole (t := ℓ) ne (thr_precise (target 1)) (thr_precise (target 2)) rfl (cycle ℓ)
  refine ⟨(one_held (lvl := T.lvl) ne rfl rfl).1, HasStart.of_start sub st ⟨_, fit⟩,
    uniform_cycle s subset_rfl ?_⟩
  rintro u (h | h)
  · obtain rfl : u = q := h
    refine ⟨3, {2}, LCell.full false (target 1), _, rfl, join_comm (join_cell_cell2 ne _ _),
      rfl, rfl, ?_⟩
    change Below 1 3 {2}
    norm_num [Below]
  · obtain rfl : u = half 3 1 ℓ := h
    refine ⟨3, ∅, halfCell false (target 1), _, rfl, join_emp _, rfl, rfl, ?_⟩
    change Below 1 3 ∅
    norm_num [Below]

end SSA.Pool.EqualCeiling
