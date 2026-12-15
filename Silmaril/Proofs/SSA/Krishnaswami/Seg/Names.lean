module

public import Silmaril.SSA.Krishnaswami.Seg.Names.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/Names.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe a

namespace SSA.Seg

open Nom

variable {𝔸 : Type a} [DecidableEq 𝔸] [Infinite 𝔸]

section Res

variable {A : Type*} [Nominal 𝔸 A]

theorem proof_supp_nu_subset (B : Finset 𝔸) (o : Res 𝔸 A) : supp (Res.nu B o) ⊆ supp o \ B := by
  induction o using Res.ind with
  | h D x =>
    rw [Res.nu_mk, Res.supp_mk, Res.supp_mk]
    intro a ha
    simp only [Finset.mem_sdiff, Finset.mem_union, not_or] at ha ⊢
    exact ⟨⟨ha.1, ha.2.2⟩, ha.2.1⟩

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem proof_disjoint_map_of_fixes {π : FinPerm 𝔸} {s C : Finset 𝔸} (hπ : ∀ a ∈ s, π a = a)
    (h : Disjoint C s) : Disjoint (C.map π.toEmbedding) s := by
  refine Finset.disjoint_left.2 fun a ha hs => ?_
  rw [FinPerm.mem_map] at ha
  have e : π⁻¹ a = a := by
    conv_lhs => rw [← hπ a hs]
    exact FinPerm.inv_apply_self π a
  rw [e] at ha
  exact Finset.disjoint_left.1 h ha hs

theorem proof_nu_perm_eq (o : Res 𝔸 A) {B B' t : Finset 𝔸} {π : FinPerm 𝔸} (ho : supp o ⊆ t)
    (h1 : ∀ a ∈ t, a ∉ B → π a = a) (h2 : ∀ a ∈ t, (a ∈ B ↔ π a ∈ B')) :
    Res.nu B' (π • o) = Res.nu B o := by
  induction o using Res.ind with
  | h C y =>
    rw [Res.smul_mk, Res.nu_mk, Res.nu_mk]
    refine (Res.mk_eq_mk.2 ⟨π, rfl, fun a ha => ?_⟩).symm
    by_cases hC : a ∈ C
    · refine ⟨fun hn => absurd (Finset.mem_union_right _ hC) hn, fun _ => ?_, fun _ =>
        Finset.mem_union_right _ hC⟩
      exact Finset.mem_union_right _ (FinPerm.mem_map.2 (by rw [FinPerm.inv_apply_self]; exact hC))
    · have hat : a ∈ t := ho (by rw [Res.supp_mk]; exact Finset.mem_sdiff.2 ⟨ha, hC⟩)
      have hπC : π a ∉ C.map π.toEmbedding := fun h =>
        hC (by rw [FinPerm.mem_map, FinPerm.inv_apply_self] at h; exact h)
      refine ⟨fun hn => h1 a hat fun hB => hn (Finset.mem_union_left _ hB), fun h => ?_, fun h => ?_⟩
      · rcases Finset.mem_union.1 h with hB | hC'
        · exact Finset.mem_union_left _ ((h2 a hat).1 hB)
        · exact absurd hC' hC
      · rcases Finset.mem_union.1 h with hB | hC'
        · exact Finset.mem_union_left _ ((h2 a hat).2 hB)
        · exact absurd hC' hπC

end Res

variable {P : Type*} [Nominal 𝔸 P] {L : Type*} [Nominal 𝔸 L]
  {X : Type*} [Nominal 𝔸 X] {Y : Type*} [Nominal 𝔸 Y] {Z : Type*} [Nominal 𝔸 Z]

section NuO

variable {A : Type*} [Nominal 𝔸 A] {A' : Type*} [Nominal 𝔸 A']

theorem proof_nuO_empty (O : Obs (Res 𝔸 L) (Res 𝔸 A)) : nuO ∅ O = O := by
  refine Obs.ext' (fun m e => ?_) (fun d => ?_) Iff.rfl
  · constructor
    · rintro ⟨o, h, rfl⟩
      rwa [nu_empty]
    · exact fun h => ⟨e, h, nu_empty e⟩
  · constructor
    · rintro ⟨d₀, h, rfl⟩
      rwa [nu_empty]
    · exact fun h => ⟨d, h, nu_empty d⟩

theorem proof_nuO_union (B C : Finset 𝔸) (O : Obs (Res 𝔸 L) (Res 𝔸 A)) :
    nuO (B ∪ C) O = nuO B (nuO C O) := by
  refine Obs.ext' (fun m e => ?_) (fun d => ?_) Iff.rfl
  · constructor
    · rintro ⟨o, h, rfl⟩
      exact ⟨Res.nu C o, ⟨o, h, rfl⟩, (nu_union B C o).symm⟩
    · rintro ⟨_, ⟨o, h, rfl⟩, rfl⟩
      exact ⟨o, h, nu_union B C o⟩
  · constructor
    · rintro ⟨d₀, h, rfl⟩
      exact ⟨Res.nu C d₀, ⟨d₀, h, rfl⟩, (nu_union B C d₀).symm⟩
    · rintro ⟨_, ⟨d₀, h, rfl⟩, rfl⟩
      exact ⟨d₀, h, nu_union B C d₀⟩

theorem proof_nuO_ret (B : Finset 𝔸) (o : Res 𝔸 A) :
    nuO B (Obs.ret o : Obs (Res 𝔸 L) (Res 𝔸 A)) = Obs.ret (Res.nu B o) := by
  refine Obs.ext' (fun m e => ?_) (fun d => ?_) Iff.rfl
  · constructor
    · rintro ⟨o', h, rfl⟩
      obtain ⟨rfl, rfl⟩ := Obs.mem_ret_ex.1 h
      exact Obs.mem_ret_ex.2 ⟨rfl, rfl⟩
    · intro h
      obtain ⟨rfl, rfl⟩ := Obs.mem_ret_ex.1 h
      exact ⟨o, Obs.mem_ret_ex.2 ⟨rfl, rfl⟩, rfl⟩
  · constructor
    · rintro ⟨d₀, h, -⟩
      exact h.elim
    · exact fun h => h.elim

theorem proof_nuO_bind (B : Finset 𝔸) (O : Obs (Res 𝔸 L) (Res 𝔸 A))
    (h h' : Res 𝔸 A → Obs (Res 𝔸 L) (Res 𝔸 A'))
    (hh : ∀ m o, (m, o) ∈ O.ex → h' (Res.nu B o) = nuO B (h o)) :
    nuO B (Obs.bind O h) = Obs.bind (nuO B O) h' := by
  refine Obs.ext' (fun m e => ?_) (fun d => ?_) ?_
  · constructor
    · rintro ⟨o₂, ⟨m₁, o₁, m₂, h1, h2, e1⟩, rfl⟩
      refine ⟨m₁, Res.nu B o₁, m₂, ⟨o₁, h1, rfl⟩, ?_, e1⟩
      rw [hh m₁ o₁ h1]
      exact ⟨o₂, h2, rfl⟩
    · rintro ⟨m₁, _, m₂, ⟨o₁, h1, rfl⟩, h2, rfl⟩
      rw [hh m₁ o₁ h1] at h2
      obtain ⟨o₂, h2, rfl⟩ := h2
      exact ⟨o₂, ⟨m₁, o₁, m₂, h1, h2, rfl⟩, rfl⟩
  · constructor
    · rintro ⟨d₀, hd | ⟨m, o, h1, h2⟩, rfl⟩
      · exact Or.inl ⟨d₀, hd, rfl⟩
      · refine Or.inr ⟨m, Res.nu B o, ⟨o, h1, rfl⟩, ?_⟩
        rw [hh m o h1]
        exact ⟨d₀, h2, rfl⟩
    · rintro (⟨d₀, hd, rfl⟩ | ⟨m, _, ⟨o, h1, rfl⟩, h2⟩)
      · exact ⟨d₀, Or.inl hd, rfl⟩
      · rw [hh m o h1] at h2
        obtain ⟨d₀, h2, rfl⟩ := h2
        exact ⟨d₀, Or.inr ⟨m, o, h1, h2⟩, rfl⟩
  · constructor
    · rintro (hi | ⟨m, o, h1, h2⟩)
      · exact Or.inl hi
      · refine Or.inr ⟨m, Res.nu B o, ⟨o, h1, rfl⟩, ?_⟩
        rw [hh m o h1]
        exact h2
    · rintro (hi | ⟨m, _, ⟨o, h1, rfl⟩, h2⟩)
      · exact Or.inl hi
      · rw [hh m o h1] at h2
        exact Or.inr ⟨m, o, h1, h2⟩

end NuO

theorem NSupp.proof_mono {s t : Finset 𝔸} {f : X → P → NObs 𝔸 P L Y} (h : NSupp s f) (hst : s ⊆ t) :
    NSupp t f where
  ex π hπ := h.ex π fun a ha => hπ a (hst ha)
  dead π hπ := h.dead π fun a ha => hπ a (hst ha)
  inf π hπ := h.inf π fun a ha => hπ a (hst ha)
  supp_ex x p m o ho := (h.supp_ex x p m o ho).trans (Finset.union_subset_union_left hst)
  supp_dead x p d hd := (h.supp_dead x p d hd).trans (Finset.union_subset_union_left hst)

theorem proof_nuO_rep_le {s : Finset 𝔸} {f : X → P → NObs 𝔸 P L Y} (hf : NSupp s f)
    {B B' : Finset 𝔸} {x x' : X} {p p' : P} (hB : Disjoint B s) (hB' : Disjoint B' s)
    (h : Res.mk B (x, p) = Res.mk B' (x', p')) :
    Obs.Le (nuO B (f x p)) (nuO B' (f x' p')) := by
  obtain ⟨π, hπ, hs, h1, h2⟩ := Res.exists_perm_of_mk_eq h s hB hB'
  obtain ⟨rfl, rfl⟩ : π • x = x' ∧ π • p = p' := Prod.mk.inj hπ
  have h1' : ∀ a ∈ s ∪ (supp x ∪ supp p), a ∉ B → π a = a := by
    intro a ha hn
    rcases Finset.mem_union.1 ha with ha | ha
    · exact hs a ha
    · exact h1 a (by rw [supp_prod]; exact ha) hn
  have h2' : ∀ a ∈ s ∪ (supp x ∪ supp p), (a ∈ B ↔ π a ∈ B') := by
    intro a ha
    rcases Finset.mem_union.1 ha with ha | ha
    · rw [hs a ha]
      exact ⟨fun hb => absurd ha (Finset.disjoint_left.1 hB hb),
        fun hb => absurd ha (Finset.disjoint_left.1 hB' hb)⟩
    · exact h2 a (by rw [supp_prod]; exact ha)
  refine ⟨?_, ?_, hf.inf π hs x p⟩
  · rintro ⟨m, e⟩ ⟨o, ho, rfl⟩
    exact ⟨π • o, hf.ex π hs x p m o ho, proof_nu_perm_eq o (hf.supp_ex x p m o ho) h1' h2'⟩
  · rintro d ⟨d₀, hd, rfl⟩
    exact ⟨π • d₀, hf.dead π hs x p d₀ hd, proof_nu_perm_eq d₀ (hf.supp_dead x p d₀ hd) h1' h2'⟩

theorem proof_ext_mk {s : Finset 𝔸} {f : X → P → NObs 𝔸 P L Y} (hf : NSupp s f) {B : Finset 𝔸}
    (hB : Disjoint B s) (x : X) (p : P) : ext f (Res.mk B (x, p)) = nuO B (f x p) := by
  have key : ∀ s' B' x' p', NSupp s' f → Disjoint B' s' → Res.mk B (x, p) = Res.mk B' (x', p') →
      Obs.Le (nuO B' (f x' p')) (nuO B (f x p)) := by
    intro s' B' x' p' hf' hB' e
    obtain ⟨B'', ⟨x'', p''⟩, e', hB''⟩ := Res.exists_rep_disjoint (Res.mk B (x, p)) (s ∪ s')
    have h1 := proof_nuO_rep_le hf' hB' (Finset.disjoint_of_subset_right Finset.subset_union_right hB'')
      (e.symm.trans e')
    have h2 := proof_nuO_rep_le hf (Finset.disjoint_of_subset_right Finset.subset_union_left hB'') hB
      e'.symm
    exact ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, fun hi => h2.2.2 (h1.2.2 hi)⟩
  refine Obs.Le.antisymm ⟨?_, ?_, ?_⟩ ⟨?_, ?_, ?_⟩
  · rintro e ⟨s', B', x', p', hf', hB', hk, he⟩
    exact (key s' B' x' p' hf' hB' hk).1 he
  · rintro d ⟨s', B', x', p', hf', hB', hk, hd⟩
    exact (key s' B' x' p' hf' hB' hk).2.1 hd
  · rintro ⟨s', B', x', p', hf', hB', hk, hi⟩
    exact (key s' B' x' p' hf' hB' hk).2.2 hi
  · exact fun e he => ⟨s, B, x, p, hf, hB, rfl, he⟩
  · exact fun d hd => ⟨s, B, x, p, hf, hB, rfl, hd⟩
  · exact fun hi => ⟨s, B, x, p, hf, hB, rfl, hi⟩

theorem proof_ext_nu {s : Finset 𝔸} {f : X → P → NObs 𝔸 P L Y} (hf : NSupp s f) {B : Finset 𝔸}
    (hB : Disjoint B s) (k : Res 𝔸 (X × P)) : ext f (Res.nu B k) = nuO B (ext f k) := by
  obtain ⟨C, ⟨x, p⟩, rfl, hC⟩ := Res.exists_rep_disjoint k s
  rw [Res.nu_mk, proof_ext_mk hf (Finset.disjoint_union_left.2 ⟨hB, hC⟩), proof_ext_mk hf hC, proof_nuO_union]

theorem NSupp.proof_ext {s : Finset 𝔸} {f : X → P → NObs 𝔸 P L Y} (hf : NSupp s f)
    (k : Res 𝔸 (X × P)) :
    (∀ π : FinPerm 𝔸, (∀ a ∈ s, π a = a) →
      (∀ m o, (m, o) ∈ (ext f k).ex → (m, π • o) ∈ (ext f (π • k)).ex) ∧
      (∀ d, d ∈ (ext f k).dead → π • d ∈ (ext f (π • k)).dead) ∧
      ((ext f k).inf → (ext f (π • k)).inf)) ∧
    (∀ m o, (m, o) ∈ (ext f k).ex → supp o ⊆ s ∪ supp k) ∧
    (∀ d, d ∈ (ext f k).dead → supp d ⊆ s ∪ supp k) := by
  obtain ⟨C, ⟨x, p⟩, rfl, hC⟩ := Res.exists_rep_disjoint k s
  have hsub : ∀ t : Finset 𝔸, t ⊆ s ∪ (supp x ∪ supp p) → t \ C ⊆ s ∪ supp (Res.mk C (x, p)) := by
    intro t ht a ha
    obtain ⟨ha1, ha2⟩ := Finset.mem_sdiff.1 ha
    rcases Finset.mem_union.1 (ht ha1) with h | h
    · exact Finset.mem_union_left _ h
    · refine Finset.mem_union_right _ ?_
      rw [Res.supp_mk, supp_prod]
      exact Finset.mem_sdiff.2 ⟨h, ha2⟩
  rw [proof_ext_mk hf hC]
  refine ⟨fun π hπ => ?_, ?_, ?_⟩
  · have e : π • Res.mk C (x, p) = Res.mk (C.map π.toEmbedding) (π • x, π • p) := rfl
    rw [e, proof_ext_mk hf (proof_disjoint_map_of_fixes hπ hC)]
    refine ⟨?_, ?_, hf.inf π hπ x p⟩
    · rintro m _ ⟨o, ho, rfl⟩
      exact ⟨π • o, hf.ex π hπ x p m o ho, (smul_nu π C o).symm⟩
    · rintro _ ⟨d₀, hd, rfl⟩
      exact ⟨π • d₀, hf.dead π hπ x p d₀ hd, (smul_nu π C d₀).symm⟩
  · rintro m _ ⟨o, ho, rfl⟩
    exact (proof_supp_nu_subset C o).trans
      ((Finset.sdiff_subset_sdiff (hf.supp_ex x p m o ho) subset_rfl).trans
        (hsub _ subset_rfl))
  · rintro _ ⟨d₀, hd, rfl⟩
    exact (proof_supp_nu_subset C d₀).trans
      ((Finset.sdiff_subset_sdiff (hf.supp_dead x p d₀ hd) subset_rfl).trans
        (hsub _ subset_rfl))

theorem proof_nsupp_nret : NSupp (∅ : Finset 𝔸) (nret : X → P → NObs 𝔸 P L X) where
  ex π _ x p m o ho := by
    obtain ⟨rfl, rfl⟩ := Obs.mem_ret_ex.1 ho
    exact Obs.mem_ret_ex.2 ⟨rfl, rfl⟩
  dead _ _ _ _ _ hd := hd.elim
  inf _ _ _ _ hi := hi.elim
  supp_ex x p m o ho := by
    obtain ⟨-, rfl⟩ := Obs.mem_ret_ex.1 ho
    rw [Res.supp_mk, supp_prod]
    exact Finset.sdiff_subset.trans Finset.subset_union_right
  supp_dead _ _ _ hd := hd.elim

theorem proof_ext_nret (k : Res 𝔸 (X × P)) : ext (nret : X → P → NObs 𝔸 P L X) k = Obs.ret k := by
  induction k using Res.ind with
  | h B xp =>
    obtain ⟨x, p⟩ := xp
    rw [proof_ext_mk proof_nsupp_nret (Finset.disjoint_empty_right B)]
    show nuO B (Obs.ret (Res.mk ∅ (x, p))) = _
    rw [proof_nuO_ret, Res.nu_mk, Finset.union_empty]

theorem NSupp.proof_nbind {s t : Finset 𝔸} {f : X → P → NObs 𝔸 P L Y} {g : Y → P → NObs 𝔸 P L Z}
    (hf : NSupp s f) (hg : NSupp t g) : NSupp (s ∪ t) fun x p => nbind (f x) g p where
  ex π hπ x p m o ho := by
    obtain ⟨m₁, o₁, m₂, h1, h2, rfl⟩ := ho
    have hπs : ∀ a ∈ s, π a = a := fun a ha => hπ a (Finset.mem_union_left _ ha)
    have hπt : ∀ a ∈ t, π a = a := fun a ha => hπ a (Finset.mem_union_right _ ha)
    exact ⟨m₁, π • o₁, m₂, hf.ex π hπs x p m₁ o₁ h1, ((hg.proof_ext o₁).1 π hπt).1 m₂ o h2, rfl⟩
  dead π hπ x p d hd := by
    have hπs : ∀ a ∈ s, π a = a := fun a ha => hπ a (Finset.mem_union_left _ ha)
    have hπt : ∀ a ∈ t, π a = a := fun a ha => hπ a (Finset.mem_union_right _ ha)
    rcases hd with hd | ⟨m, o, h1, h2⟩
    · exact Or.inl (hf.dead π hπs x p d hd)
    · exact Or.inr ⟨m, π • o, hf.ex π hπs x p m o h1, ((hg.proof_ext o).1 π hπt).2.1 d h2⟩
  inf π hπ x p hi := by
    have hπs : ∀ a ∈ s, π a = a := fun a ha => hπ a (Finset.mem_union_left _ ha)
    have hπt : ∀ a ∈ t, π a = a := fun a ha => hπ a (Finset.mem_union_right _ ha)
    rcases hi with hi | ⟨m, o, h1, h2⟩
    · exact Or.inl (hf.inf π hπs x p hi)
    · exact Or.inr ⟨m, π • o, hf.ex π hπs x p m o h1, ((hg.proof_ext o).1 π hπt).2.2 h2⟩
  supp_ex x p m o ho := by
    obtain ⟨m₁, o₁, m₂, h1, h2, rfl⟩ := ho
    intro a ha
    rcases Finset.mem_union.1 ((hg.proof_ext o₁).2.1 m₂ o h2 ha) with h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
    · rcases Finset.mem_union.1 (hf.supp_ex x p m₁ o₁ h1 h) with h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
      · exact Finset.mem_union_right _ h
  supp_dead x p d hd := by
    intro a ha
    rcases hd with hd | ⟨m, o, h1, h2⟩
    · rcases Finset.mem_union.1 (hf.supp_dead x p d hd ha) with h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
      · exact Finset.mem_union_right _ h
    · rcases Finset.mem_union.1 ((hg.proof_ext o).2.2 d h2 ha) with h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
      · rcases Finset.mem_union.1 (hf.supp_ex x p m o h1 h) with h | h
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
        · exact Finset.mem_union_right _ h

theorem proof_ext_nbind {s t : Finset 𝔸} {f : X → P → NObs 𝔸 P L Y} {g : Y → P → NObs 𝔸 P L Z}
    (hf : NSupp s f) (hg : NSupp t g) (k : Res 𝔸 (X × P)) :
    ext (fun x p => nbind (f x) g p) k = Obs.bind (ext f k) (ext g) := by
  obtain ⟨B, ⟨x, p⟩, rfl, hB⟩ := Res.exists_rep_disjoint k (s ∪ t)
  have hBs : Disjoint B s := Finset.disjoint_of_subset_right Finset.subset_union_left hB
  have hBt : Disjoint B t := Finset.disjoint_of_subset_right Finset.subset_union_right hB
  rw [proof_ext_mk (hf.proof_nbind hg) hB, proof_ext_mk hf hBs]
  exact proof_nuO_bind B (f x p) (ext g) (ext g) fun _ o _ => proof_ext_nu hg hBt o

end SSA.Seg
