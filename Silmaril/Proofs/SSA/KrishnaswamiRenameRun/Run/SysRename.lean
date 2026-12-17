module

public import Silmaril.SSA.KrishnaswamiRenameRun.Run.SysRename.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Machine/Run/SysRename.lean
   Revision 4a624ed5280b4ac5e75b33e45f8e074778a19d78. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA

open Nom

namespace Sys.Proofs

variable {𝔸 : Type*} {St : Type*}

variable {S : Sys St} {P : St → Prop}

theorem Reach.of_into {s s' : St} (h : (S.into P).Reach s s') : S.Reach s s' :=
  rtg_mono (fun _ _ h => h.elim (fun h => Or.inl h.1) fun ⟨b, h⟩ => Or.inr ⟨b, h.1⟩) h

theorem Reach.into_mem {s s' : St} (h : (S.into P).Reach s s') : s' = s ∨ P s' := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ ht _ =>
    rcases ht with hs | ⟨b, hm⟩
    · exact Or.inr hs.2
    · exact Or.inr hm.2

theorem Inf.of_into {s : St} (h : (S.into P).Inf s) : S.Inf s :=
  inf_of (U := S.into P) (V := S) (R := Eq) (fun _ _ u' e hr => ⟨u', e ▸ Reach.of_into hr, rfl⟩)
    (fun u _ u' e hm => ⟨u, u', e ▸ Reach.refl u, hm.1, rfl⟩) rfl h

theorem Div.of_into {s : St} (h : (S.into P).Div s) : S.Div s :=
  div_of (U := S.into P) (V := S) (R := Eq) (fun _ _ u' e hs => ⟨u', e ▸ hs.1, rfl⟩)
    (fun _ _ e hb => e ▸ hb) rfl h

theorem exists_perm_into (π : FinPerm 𝔸) (A A' : Finset 𝔸) {F : Set 𝔸} (hF : F.Infinite) :
    ∃ π' : FinPerm 𝔸, (∀ a ∈ A, π' a = π a) ∧ ∀ a ∈ A', a ∉ A → π' a ∈ F := by
  classical
  let T : Finset 𝔸 := A.map π.toEmbedding
  have : Infinite ↥(F \ (↑T : Set 𝔸)) := (hF.sdiff T.finite_toSet).to_subtype
  obtain ⟨g⟩ : Nonempty ({a // a ∈ A' \ A} ↪ ↥(F \ (↑T : Set 𝔸))) :=
    ⟨(Fintype.equivFin {a // a ∈ A' \ A}).toEmbedding.trans
      (Fin.valEmbedding.trans (Infinite.natEmbedding ↥(F \ (↑T : Set 𝔸))))⟩
  let f : 𝔸 → 𝔸 := fun a => if h : a ∈ A' \ A then (g ⟨a, h⟩ : 𝔸) else π a
  have hfB : ∀ a (h : a ∈ A' \ A), f a = g ⟨a, h⟩ := fun a h => by simp only [f, h, ↓reduceDIte]
  have hfA : ∀ a, a ∉ A' \ A → f a = π a := fun a h => by simp only [f, h, ↓reduceDIte]
  have hgF : ∀ a (h : a ∈ A' \ A), (g ⟨a, h⟩ : 𝔸) ∈ F ∧ (g ⟨a, h⟩ : 𝔸) ∉ T := fun a h =>
    ⟨(g ⟨a, h⟩).2.1, fun hT => (g ⟨a, h⟩).2.2 (Finset.mem_coe.2 hT)⟩
  have hπT : ∀ a ∈ A', a ∉ A' \ A → π a ∈ T := fun a ha h => by
    have haA : a ∈ A := by
      by_contra hn
      exact h (Finset.mem_sdiff.2 ⟨ha, hn⟩)
    exact Finset.mem_map.2 ⟨a, haA, rfl⟩
  have hinj : Set.InjOn f (↑(A' ∪ A) : Set 𝔸) := by
    intro a ha b hb hab
    have ha' : a ∉ A' \ A → π a ∈ T := fun h => by
      rcases Finset.mem_union.1 (Finset.mem_coe.1 ha) with h1 | h1
      · exact hπT a h1 h
      · exact Finset.mem_map.2 ⟨a, h1, rfl⟩
    have hb' : b ∉ A' \ A → π b ∈ T := fun h => by
      rcases Finset.mem_union.1 (Finset.mem_coe.1 hb) with h1 | h1
      · exact hπT b h1 h
      · exact Finset.mem_map.2 ⟨b, h1, rfl⟩
    by_cases h1 : a ∈ A' \ A <;> by_cases h2 : b ∈ A' \ A
    · rw [hfB a h1, hfB b h2] at hab
      exact congrArg Subtype.val (g.injective (Subtype.ext hab))
    · rw [hfB a h1, hfA b h2] at hab
      exact ((hgF a h1).2 (hab ▸ hb' h2)).elim
    · rw [hfA a h1, hfB b h2] at hab
      exact ((hgF b h2).2 (hab ▸ ha' h1)).elim
    · rw [hfA a h1, hfA b h2] at hab
      exact π.injective hab
  obtain ⟨ρ, h1, -⟩ := exists_perm_extend (A' ∪ A) f hinj
  refine ⟨ρ, fun a ha => ?_, fun a ha hn => ?_⟩
  · rw [h1 a (Finset.mem_union_right _ ha),
      hfA a fun h => (Finset.mem_sdiff.1 h).2 ha]
  · rw [h1 a (Finset.mem_union_left _ ha), hfB a (Finset.mem_sdiff.2 ⟨ha, hn⟩)]
    exact (hgF a _).1

namespace Renames

variable {act : FinPerm 𝔸 → St → St} {nm : St → Finset 𝔸} {K : St → Prop}

theorem reach (hR : S.Renames act nm K) {v w : St} (hK : K v) (h : S.Reach v w) :
    K w ∧ nm v ⊆ nm w := by
  induction h with
  | refl => exact ⟨hK, Finset.Subset.refl _⟩
  | tail _ ht ih =>
    obtain ⟨h1, h2⟩ := hR.keep _ _ ih.1 ht
    exact ⟨h1, ih.2.trans h2⟩

theorem bound_mono (hR : S.Renames act nm K) {x y : St} (π : FinPerm 𝔸) {U : Set 𝔸}
    (hxy : nm x ⊆ nm y) (hb : (↑(nm (act π y)) : Set 𝔸) ⊆ U) :
    (↑(nm (act π x)) : Set 𝔸) ⊆ U := by
  refine subset_trans ?_ hb
  rw [hR.nm_act, hR.nm_act]
  exact Finset.coe_subset.2 (Finset.map_subset_map.2 hxy)

theorem act_congr (hR : S.Renames act nm K) {v : St} (hK : K v) {π π' : FinPerm 𝔸}
    (h : ∀ a ∈ nm v, π' a = π a) : act π' v = act π v := by
  have h1 : act (π⁻¹ * π') v = v := hR.fixes _ v hK fun a ha => by
    rw [FinPerm.mul_apply, h a ha, FinPerm.inv_apply_self]
  have h2 : π' = π * (π⁻¹ * π') := by rw [mul_inv_cancel_left]
  rw [h2, hR.mul, h1]

theorem extend (hR : S.Renames act nm K) {s₀ v v' : St} (hKv : K v) (h0 : nm s₀ ⊆ nm v)
    {F : Set 𝔸} (hF : F.Infinite) (π : FinPerm 𝔸) (hπ : ∀ a ∈ nm s₀, π a = a)
    (hb : (↑(nm (act π v)) : Set 𝔸) ⊆ ↑(nm s₀) ∪ F) :
    ∃ π' : FinPerm 𝔸, (∀ a ∈ nm s₀, π' a = a) ∧ act π' v = act π v ∧
      (↑(nm (act π' v')) : Set 𝔸) ⊆ ↑(nm s₀) ∪ F := by
  obtain ⟨π', h1, h2⟩ := exists_perm_into π (nm v) (nm v') hF
  refine ⟨π', fun a ha => (h1 a (h0 ha)).trans (hπ a ha), Renames.act_congr hR hKv h1, ?_⟩
  intro b hb'
  rw [hR.nm_act, Finset.mem_coe, FinPerm.mem_map] at hb'
  have hbe : π' (π'⁻¹ b) = b := FinPerm.apply_inv_self π' b
  by_cases hv : π'⁻¹ b ∈ nm v
  · refine hb ?_
    rw [hR.nm_act, Finset.mem_coe, FinPerm.mem_map, ← hbe, h1 _ hv, FinPerm.inv_apply_self]
    exact hv
  · exact Or.inr (hbe ▸ h2 _ hb' hv)

theorem reach_into (hR : S.Renames act nm K) {good : St → Prop}
    (hgood : ∀ x y, S.tr x y → good y → good x) {s₀ v w : St} (hK₀ : K s₀) {F : Set 𝔸}
    (π : FinPerm 𝔸) (hπ : ∀ a ∈ nm s₀, π a = a) (hs : S.Reach s₀ v) (h : S.Reach v w)
    (hb : (↑(nm (act π w)) : Set 𝔸) ⊆ ↑(nm s₀) ∪ F) (hg : good w) :
    (S.into (Renamed S act nm s₀ F good)).Reach (act π v) (act π w) := by
  induction h with
  | refl => exact Reach.refl _
  | @tail x w hvx ht ih =>
    have hsx : S.Reach s₀ x := hs.trans hvx
    have hKx : K x := (Renames.reach hR hK₀ hsx).1
    have hxw := (hR.keep _ _ hKx ht).2
    have hP : Renamed S act nm s₀ F good (act π w) :=
      ⟨hb, π, w, hπ, hsx.tail ht, hg, rfl⟩
    refine (ih (Renames.bound_mono hR π hxw hb) (hgood _ _ ht hg)).tail ?_
    have hS := hR.sim π s₀ hK₀ hπ
    rcases ht with hst | ⟨b, hm⟩
    · obtain ⟨_, h1, rfl⟩ := hS.step x _ w rfl hst
      exact Or.inl ⟨h1, hP⟩
    · obtain ⟨b', _, h1, -, rfl⟩ := hS.move x _ b w rfl hm
      exact Or.inr ⟨b', h1, hP⟩

end Renames

variable {act : FinPerm 𝔸 → St → St} {nm : St → Finset 𝔸} {K : St → Prop}

theorem Inf.rename (hR : S.Renames act nm K) {s₀ : St} (hK₀ : K s₀) {F : Set 𝔸}
    (hF : F.Infinite) (h : S.Inf s₀) : (S.into (Renamed S act nm s₀ F S.Inf)).Inf s₀ := by
  refine ⟨Renamed S act nm s₀ F S.Inf,
    ⟨Set.subset_union_left, 1, s₀, fun _ _ => rfl, Reach.refl _, h,
      (hR.fixes 1 s₀ hK₀ fun _ _ => rfl).symm⟩, ?_⟩
  rintro u ⟨hb, π, v, hπ, hs, hi, rfl⟩
  obtain ⟨v₁, v₂, hr, hm, hi₂⟩ := hi.unfold
  obtain ⟨hKv, h0⟩ := Renames.reach hR hK₀ hs
  have hKv₁ := (Renames.reach hR hKv hr).1
  have h12 := (hR.keep _ _ hKv₁ (Or.inr ⟨true, hm⟩)).2
  have hvv₂ : nm v ⊆ nm v₂ := (Renames.reach hR hKv hr).2.trans h12
  obtain ⟨π', hπ', he, hb'⟩ := Renames.extend hR (v' := v₂) hKv h0 hF π hπ hb
  have hP : Renamed S act nm s₀ F S.Inf (act π' v₂) :=
    ⟨hb', π', v₂, hπ', (hs.trans hr).tail (Or.inr ⟨true, hm⟩), hi₂, rfl⟩
  have hreach := Renames.reach_into hR (good := S.Inf) (fun x y ht hy => Inf.of_reach
    (Relation.ReflTransGen.single ht) hy) hK₀ π' hπ' hs hr (Renames.bound_mono hR π' h12 hb')
    (Inf.of_move hm hi₂)
  obtain ⟨b', _, h1, hb1, rfl⟩ := (hR.sim π' s₀ hK₀ hπ').move v₁ _ true v₂ rfl hm
  rw [hb1 rfl] at h1
  exact ⟨act π' v₁, act π' v₂, he ▸ hreach, ⟨h1, hP⟩, hP⟩

theorem Div.rename (hR : S.Renames act nm K) {s₀ : St} (hK₀ : K s₀) {F : Set 𝔸}
    (hF : F.Infinite) (h : S.Div s₀) : (S.into (Renamed S act nm s₀ F S.Div)).Div s₀ := by
  refine ⟨Renamed S act nm s₀ F S.Div,
    ⟨Set.subset_union_left, 1, s₀, fun _ _ => rfl, Reach.refl _, h,
      (hR.fixes 1 s₀ hK₀ fun _ _ => rfl).symm⟩, ?_⟩
  rintro u ⟨hb, π, v, hπ, hs, hd, rfl⟩
  have hS := hR.sim π s₀ hK₀ hπ
  rcases hd.unfold with hbot | ⟨v', hst, hd'⟩
  · exact Or.inl (hS.bot v _ rfl hbot)
  · obtain ⟨hKv, h0⟩ := Renames.reach hR hK₀ hs
    obtain ⟨π', hπ', he, hb'⟩ := Renames.extend hR (v' := v') hKv h0 hF π hπ hb
    have hP : Renamed S act nm s₀ F S.Div (act π' v') :=
      ⟨hb', π', v', hπ', hs.tail (Or.inl hst), hd', rfl⟩
    obtain ⟨_, h1, rfl⟩ := (hR.sim π' s₀ hK₀ hπ').step v _ v' rfl hst
    exact Or.inr ⟨act π' v', he ▸ ⟨h1, hP⟩, hP⟩

end Sys.Proofs

end SSA
