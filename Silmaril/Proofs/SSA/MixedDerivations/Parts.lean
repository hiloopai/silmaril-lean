module

public import Silmaril.SSA.MixedDerivations.Parts.Defs

public section
namespace Silmaril.Proofs.SSA.MixedDerivations
open Silmaril.SSA.MixedDerivations
open _root_.SSA SSA.Nom SSA.RAV SSA.SepAlg Silmaril.SSA.MixedSafety
open scoped ProdAlg

variable {𝔸 F L : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 F] [Nominal 𝔸 L]
  {a b p : Atomic.APart 𝔸 F L} {V U : RA.View 𝔸} {D : Finset 𝔸}
  {sem : L → Set (Part 𝔸 (State 𝔸 F) L)} {φ : L}

/-- Lift a split of the assertion state inside one fixed whole. -/
theorem split {x y : Part 𝔸 (State 𝔸 F) L} (hk : Known D V p) (hj : Join x y (project p)) :
    ∃ a b, Join a b p ∧ project a = x ∧ project b = y ∧ Known D V a ∧ Known D V b := by
  obtain ⟨m, n, hm, hx, hy⟩ := erase_split hj.1.1
  have hab : Join ((m, x.1.2), x.2) ((n, y.1.2), y.2) p := ⟨⟨hm, hj.1.2⟩, hj.2⟩
  exact ⟨_, _, hab, Prod.ext (Prod.ext hx rfl) rfl, Prod.ext (Prod.ext hy rfl) rfl,
    (known_join hab).mp hk⟩

/-- Erasure is injective on the subparts of any *one* whole. -/
theorem sub_unique (ha : Sub a p) (hb : Sub b p) (e : project a = project b) : a = b := by
  obtain ⟨r, hr⟩ := ha
  obtain ⟨s, hs⟩ := hb
  obtain ⟨⟨hm, hc⟩, ht⟩ := And.intro (Prod.mk.inj (Prod.mk.inj e).1) (Prod.mk.inj e).2
  exact Prod.ext (Prod.ext (erase_split_unique (join_comm hr.1.1) (join_comm hs.1.1) hm) hc) ht

theorem precise (hp : Precise sem φ) : RPrecise (meaning sem) φ := by
  rintro V z p q h₁ h₂ ⟨r, hr⟩ ⟨s, hs⟩
  apply sub_unique ⟨r, hr⟩ ⟨s, hs⟩
  exact hp _ _ _ h₁.1 h₂.1 ⟨_, project_join hr⟩ ⟨_, project_join hs⟩

/-- When a part arrives from a lock or a child, merge the two views
and add the names of the transferred part and the publishing view. -/
theorem arrive (hk : Known D V a) (hb : Current U b.1) (hj : Join a b p) :
    Known (D ∪ supp b ∪ supp U) (V ⊔ U) p := by
  refine ⟨(current_join hj.1).mpr ⟨hk.1.mono (RA.View.le_sup_left _ _),
    hb.mono (RA.View.le_sup_right _ _)⟩, ?_, ?_⟩
  · exact (RA.View.supp_sup_subset V U).trans (Finset.union_subset
      ((hk.2.1.trans Finset.subset_union_left).trans Finset.subset_union_left) Finset.subset_union_right)
  · rw [Atomic.cpart_w1 _ _ _ hj]
    exact (Finset.union_subset_union_left hk.2.2).trans Finset.subset_union_left

end Silmaril.Proofs.SSA.MixedDerivations
