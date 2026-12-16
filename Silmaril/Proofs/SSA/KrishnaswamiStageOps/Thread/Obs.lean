module

public import Silmaril.SSA.KrishnaswamiStageOps.Thread.Obs.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Thread/Obs.lean
   Revision e12336bd2bf1086fc0c25a4b0fdf748215ba19a5. See docs/ssa/ssa-v2/krishnaswami-stage-ops.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

section LParts

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u}
  [Nominal 𝔸 Fml]

namespace NoLockset

variable {A B : Set (LPart 𝔸 W Fml)}

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_iff (h : NoLockset A) (p : Part 𝔸 W Fml) (o : Obs) (O : Finset ℕ) :
    ((p, o.set O) : LPart 𝔸 W Fml) ∈ A ↔ ((p, o) : LPart 𝔸 W Fml) ∈ A := by
  refine ⟨fun h' => ?_, fun h' => h _ O h'⟩
  obtain ⟨O₀, hO₀⟩ := o.exists_lockset
  have h2 := h _ O₀ h'
  rw [Obs.set_set, hO₀] at h2
  exact h2

theorem proof_wand (hB : NoLockset B) :
    NoLockset {q : LPart 𝔸 W Fml | ∀ f ∈ A, ∀ w, Join q f w → w ∈ B} := by
  intro q O h f hf w hj
  have hj1 : Join q.1 f.1 w.1 := hj.1
  have hj2 : Join (q.2.set O) f.2 w.2 := hj.2
  rcases Obs.join_iff.1 hj2 with ⟨hq, hw⟩ | ⟨hf2, hw⟩
  · -- the part has no token: it is not changed
    have e : q.2.set O = q.2 := by rw [Obs.set_eq_none.1 hq]; rfl
    rw [e] at hj2
    exact h f hf w ⟨hj1, hj2⟩
  · -- the argument has no token
    have h2 := h f hf (w.1, q.2) ⟨hj1, by rw [hf2]; exact Obs.join_none_right _⟩
    have h3 := hB _ O h2
    have e : w = (w.1, q.2.set O) := Prod.ext rfl hw
    rw [e]
    exact h3

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_of_none (h : ∀ q ∈ A, q.2 = Obs.none) : NoLockset A := fun q O hq => by
  have e : ((q.1, q.2.set O) : LPart 𝔸 W Fml) = q := Prod.ext rfl (by rw [h q hq]; rfl)
  rw [e]
  exact hq

end NoLockset

end LParts

end SSA
