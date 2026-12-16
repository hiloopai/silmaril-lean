module

public import Silmaril.SSA.HeapLocal.Restriction.Defs

public section

namespace Silmaril.SSA.HeapLocal.Out.Proofs

open _root_.SSA _root_.SSA.Nom

variable {𝔸 X Y Z : Type*} [DecidableEq 𝔸] [Infinite 𝔸]
  [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {s t B D : Finset 𝔸} {f f' : X → Out 𝔸 Y} {g : Y → Out 𝔸 Z}

private theorem same (hf : FunSupports (↑s : Set 𝔸) f) {x x' : X}
    (hB : Disjoint B s) (hD : Disjoint D s) (e : Res.mk B x = Res.mk D x') :
    hide B (f x) = hide D (f x') := by
  obtain ⟨π, rfl, hπ, h₁, h₂⟩ := Res.exists_perm_of_mk_eq e s hB hD
  rw [← hf π hπ]
  have h := Seg.supp_apply_subset hf x
  cases eq : f x with
  | inr u => cases u; rfl
  | inl o =>
    rw [eq, Seg.supp_inl] at h
    refine congrArg Sum.inl (Seg.nu_perm_eq o h ?_ ?_).symm
    · intro a ha hn
      exact (Finset.mem_union.mp ha).elim (hπ a) (fun ha => h₁ a ha hn)
    · intro a ha
      rcases Finset.mem_union.mp ha with ha | ha
      · rw [hπ a ha]
        exact iff_of_false (Finset.disjoint_left.mp hB.symm ha) (Finset.disjoint_left.mp hD.symm ha)
      · exact h₂ a ha

private theorem evaluate (hf : FunSupports (↑s : Set 𝔸) f) {x : X} (hB : Disjoint B s)
    (o : Res 𝔸 X) (ho : o = Res.mk B x) : atSupport s o f = hide B (f x) := by
  let h := (o.exists_rep_disjoint s).choose_spec.choose_spec
  exact same hf h.2 hB (h.1.symm.trans ho)

/-- Any fresh representative and any support of the continuation give the same result. -/
theorem bind_ok (hf : FunSupports (↑s : Set 𝔸) f) (hB : Disjoint B s) (x : X) :
    bind (ok B x) f = hide B (f x) := by
  classical
  have hs : FsFun 𝔸 f := ⟨s, hf⟩
  change (dite _ _ _) = _
  rw [dite_eq_left hs]
  obtain ⟨D, y, hD, hd⟩ := (Res.mk B x).exists_rep_disjoint (hs.choose ∪ s)
  exact (evaluate hs.choose_spec (Disjoint.mono_right Finset.subset_union_left hd) _ hD).trans
    (same hf (Disjoint.mono_right Finset.subset_union_right hd) hB hD.symm)

theorem bind_hide (hf : FunSupports (↑s : Set 𝔸) f) (hB : Disjoint B s) (o : Out 𝔸 X) :
    bind (hide B o) f = hide B (bind o f) := by
  rcases fresh o s with rfl | ⟨D, x, rfl, hD⟩
  · rfl
  · rw [hide_ok, bind_ok hf (Finset.disjoint_union_left.mpr ⟨hB, hD⟩), hide_union, bind_ok hf hD]

theorem bind_smul (hf : FsFun 𝔸 f) (hf' : FsFun 𝔸 f') (π : FinPerm 𝔸)
    (h : ∀ x, π • f x = f' (π • x)) (o : Out 𝔸 X) :
    π • bind o f = bind (π • o) f' := by
  obtain ⟨s, hs⟩ := hf
  obtain ⟨t, ht⟩ := hf'
  rcases fresh o (s ∪ t.map π⁻¹.toEmbedding) with rfl | ⟨B, x, rfl, hb⟩
  · rfl
  · have hd : Disjoint (B.map π.toEmbedding) t := by
      apply Finset.disjoint_left.mpr
      intro a ha hat
      obtain ⟨b, hbb, rfl⟩ := Finset.mem_map.mp ha
      apply Finset.disjoint_left.mp hb hbb
      exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨_, hat, π.toPerm.symm_apply_apply b⟩)
    rw [bind_ok hs (Disjoint.mono_right Finset.subset_union_left hb), smul_ok, bind_ok ht hd,
      smul_hide, h]

theorem supports_bind (hf : FunSupports (↑s : Set 𝔸) f) (hg : FunSupports (↑t : Set 𝔸) g) :
    FunSupports (↑(s ∪ t) : Set 𝔸) (fun x => bind (f x) g) := by
  intro π h x
  rw [bind_smul ⟨t, hg⟩ ⟨t, hg⟩ π (hg π fun a ha => h a (Finset.mem_union_right _ ha)),
      hf π fun a ha => h a (Finset.mem_union_left _ ha)]

theorem bind_assoc (hf : FsFun 𝔸 f) (hg : FsFun 𝔸 g) (o : Out 𝔸 X) :
    bind (bind o f) g = bind o (fun x => bind (f x) g) := by
  obtain ⟨s, hs⟩ := hf
  obtain ⟨t, ht⟩ := hg
  rcases fresh o (s ∪ t) with rfl | ⟨B, x, rfl, hb⟩
  · rfl
  · rw [bind_ok hs (Disjoint.mono_right Finset.subset_union_left hb),
      bind_hide ht (Disjoint.mono_right Finset.subset_union_right hb), bind_ok (supports_bind hs ht) hb]

end Silmaril.SSA.HeapLocal.Out.Proofs
