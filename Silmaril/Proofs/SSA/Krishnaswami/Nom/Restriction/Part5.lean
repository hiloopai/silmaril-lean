module

public import Silmaril.SSA.Krishnaswami.Nom.Restriction.Part4.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Nom/Restriction.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA.Nom

open Equiv

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {X : Type*} [Nominal 𝔸 X]

namespace Res

theorem proof_supp_mk (B : Finset 𝔸) (x : X) : supp (mk B x) = supp x \ B := by
  apply Finset.Subset.antisymm (supp_mk_subset B x)
  intro a ha
  rw [Finset.mem_sdiff] at ha
  by_contra hns
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (supp (𝔸 := 𝔸) x ∪ supp (mk B x))
  simp only [Finset.mem_union, not_or] at hc
  have hfix : FinPerm.swap a c • mk B x = mk B x := smul_eq_of_fixes_supp fun e he =>
    FinPerm.swap_apply_of_ne_of_ne (fun h => hns (h ▸ he)) (fun h => hc.2 (h ▸ he))
  rw [smul_mk, mk_eq_mk] at hfix
  obtain ⟨π, h1, h2⟩ := hfix
  have hcs : c ∈ supp (FinPerm.swap a c • x) := by
    rw [mem_supp_smul]
    simpa using ha.1
  have hπc : π c = c := (h2 c hcs).1 fun hb => ha.2 (by simpa using mem_map_perm.mp hb)
  have : π c ∈ supp (π • FinPerm.swap a c • x) := by
    rw [mem_supp_smul]
    simpa using hcs
  rw [h1, hπc] at this
  exact hc.1 this

theorem proof_exists_rep_disjoint (o : Res 𝔸 X) (S : Finset 𝔸) :
    ∃ (B : Finset 𝔸) (x : X), o = mk B x ∧ Disjoint B S := by
  induction o using Res.ind with
  | h B x =>
    let T : Finset 𝔸 := S ∪ supp x ∪ B
    have : Infinite {a // a ∉ T} :=
      (T.finite_toSet.infinite_compl).to_subtype
    obtain ⟨g⟩ : Nonempty ({a // a ∈ B} ↪ {a // a ∉ T}) :=
      ⟨(Fintype.equivFin {a // a ∈ B}).toEmbedding.trans
        (Fin.valEmbedding.trans (Infinite.natEmbedding {a // a ∉ T}))⟩
    let f : 𝔸 → 𝔸 := fun a => if h : a ∈ B then (g ⟨a, h⟩ : 𝔸) else a
    have hfB : ∀ a (h : a ∈ B), f a = g ⟨a, h⟩ := fun a h => by simp [f, h]
    have hfT : ∀ a ∈ B, f a ∉ T := fun a h => by rw [hfB a h]; exact (g ⟨a, h⟩).2
    have hinj : Set.InjOn f (B : Set 𝔸) := by
      intro a ha b hb hab
      rw [hfB a ha, hfB b hb] at hab
      have := g.injective (Subtype.ext hab)
      exact congrArg Subtype.val this
    obtain ⟨ρ, h1, h2⟩ := exists_perm_extend B f hinj
    refine ⟨B.map ρ.toEmbedding, ρ • x, ?_, ?_⟩
    · rw [mk_eq_mk]
      refine ⟨ρ, rfl, fun a ha => ⟨fun hna => ?_, ?_⟩⟩
      · exact h2 a hna fun b hb hba => hfT b hb (by simp [T, hba, ha])
      · rw [mem_map_perm]
        simp
    · rw [Finset.disjoint_left]
      intro a ha haS
      rw [mem_map_perm] at ha
      have := hfT _ ha
      rw [← h1 _ ha] at this
      apply this
      simp [T, haS]

end Res

end SSA.Nom
