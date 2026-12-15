module

public import Silmaril.SSA.Krishnaswami.Nom.Support.Part1.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Nom/Support.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA.Nom

open Equiv

variable {𝔸 : Type*} {X Y : Type*}

section Supp

variable [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 X] [Nominal 𝔸 Y]

theorem proof_supp_smul_subset {π : FinPerm 𝔸} {x : X} {a : 𝔸} (ha : a ∈ supp (π • x)) :
    π⁻¹ a ∈ supp x := by
  have h : Supports (↑((supp x).map π.toEmbedding) : Set 𝔸) (π • x) := by
    rw [Finset.coe_map]
    exact (supp_supports x).smul π
  obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp (supp_subset h ha)
  simpa using hb

end Supp

section Prod

variable [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 X] [Nominal 𝔸 Y]

theorem proof_supp_prod (x : X) (y : Y) : supp (𝔸 := 𝔸) (x, y) = supp x ∪ supp y := by
  apply Finset.Subset.antisymm
  · refine supp_subset fun π hπ => ?_
    have h1 : π • x = x := smul_eq_of_fixes_supp fun a ha => hπ a (by simp [ha])
    have h2 : π • y = y := smul_eq_of_fixes_supp fun a ha => hπ a (by simp [ha])
    exact Prod.ext h1 h2
  · apply Finset.union_subset
    · exact supp_subset fun π hπ => congrArg Prod.fst (supp_supports (x, y) π hπ)
    · exact supp_subset fun π hπ => congrArg Prod.snd (supp_supports (x, y) π hπ)

theorem proof_supp_name (a : 𝔸) : supp (𝔸 := 𝔸) a = {a} := by
  apply Finset.Subset.antisymm
  · exact supp_subset fun π hπ => show π a = a from hπ a (by simp)
  · intro b hb
    obtain rfl : b = a := by simpa using hb
    by_contra hns
    obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (insert b (supp (𝔸 := 𝔸) b))
    simp only [Finset.mem_insert, not_or] at hc
    have h : FinPerm.swap b c • b = b := smul_eq_of_fixes_supp fun e he =>
      FinPerm.swap_apply_of_ne_of_ne (fun h => hns (h ▸ he)) (fun h => hc.2 (h ▸ he))
    change FinPerm.swap b c b = b at h
    rw [FinPerm.swap_apply_left] at h
    exact hc.1 h

end Prod

end SSA.Nom
