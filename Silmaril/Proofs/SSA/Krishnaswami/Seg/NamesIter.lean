module

public import Silmaril.SSA.Krishnaswami.Seg.NamesIter.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/NamesIter.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe a

namespace SSA.Seg

open Nom

variable {𝔸 : Type a} [DecidableEq 𝔸] [Infinite 𝔸]

section RMap

variable {A : Type*} [Nominal 𝔸 A] {A' : Type*} [Nominal 𝔸 A']

variable (g : A → A') (hg : ∀ (π : FinPerm 𝔸) (x : A), g (π • x) = π • g x)

theorem proof_supp_rmap_subset (o : Res 𝔸 A) : supp (𝔸 := 𝔸) (rmap g hg o) ⊆ supp o := by
  induction o using Res.ind with
  | h B x =>
    rw [rmap_mk, Res.supp_mk, Res.supp_mk]
    exact Finset.sdiff_subset_sdiff (supp_map_subset g hg x) subset_rfl

theorem proof_smul_rmap (π : FinPerm 𝔸) (o : Res 𝔸 A) : π • rmap g hg o = rmap g hg (π • o) := by
  induction o using Res.ind with
  | h B x =>
    rw [rmap_mk, Res.smul_mk, Res.smul_mk, rmap_mk, hg]

end RMap

variable {P : Type*} [Nominal 𝔸 P] {L : Type*} [Nominal 𝔸 L]
  {X : Type*} [Nominal 𝔸 X] {Y : Type*} [Nominal 𝔸 Y]

theorem proof_split_mk_inl (B : Finset 𝔸) (y : Y) (p : P) :
    split (Res.mk B ((Sum.inl y : Y ⊕ X), p)) = Sum.inl (Res.mk B (y, p)) := rfl

theorem proof_split_mk_inr (B : Finset 𝔸) (x : X) (p : P) :
    split (Res.mk B ((Sum.inr x : Y ⊕ X), p)) = Sum.inr (Res.mk B (x, p)) := rfl

theorem proof_split_nu (C : Finset 𝔸) (o : Res 𝔸 ((Y ⊕ X) × P)) :
    split (Res.nu C o) = Sum.map (Res.nu C) (Res.nu C) (split o) := by
  induction o using Res.ind with
  | h B ep =>
    obtain ⟨e, p⟩ := ep
    cases e <;> rfl

theorem proof_split_smul (π : FinPerm 𝔸) (o : Res 𝔸 ((Y ⊕ X) × P)) :
    split (π • o) = Sum.map (fun k => π • k) (fun k => π • k) (split o) := by
  induction o using Res.ind with
  | h B ep =>
    obtain ⟨e, p⟩ := ep
    cases e <;> rfl

theorem proof_supp_of_split_inl {o : Res 𝔸 ((Y ⊕ X) × P)} {k : Res 𝔸 (Y × P)}
    (h : split o = Sum.inl k) : supp (𝔸 := 𝔸) k = supp o := by
  induction o using Res.ind with
  | h B ep =>
    obtain ⟨e, p⟩ := ep
    cases e with
    | inl y =>
      obtain rfl : Res.mk B (y, p) = k := Sum.inl.inj h
      rw [Res.supp_mk, Res.supp_mk, supp_prod, supp_prod, supp_inl]
    | inr x => exact absurd ((proof_split_mk_inr B x p).symm.trans h) Sum.inr_ne_inl

theorem proof_supp_of_split_inr {o : Res 𝔸 ((Y ⊕ X) × P)} {k : Res 𝔸 (X × P)}
    (h : split o = Sum.inr k) : supp (𝔸 := 𝔸) k = supp o := by
  induction o using Res.ind with
  | h B ep =>
    obtain ⟨e, p⟩ := ep
    cases e with
    | inl y => exact absurd ((proof_split_mk_inl B y p).symm.trans h) Sum.inl_ne_inr
    | inr x =>
      obtain rfl : Res.mk B (x, p) = k := Sum.inr.inj h
      rw [Res.supp_mk, Res.supp_mk, supp_prod, supp_prod, supp_inr]

variable (δ : DeadAt 𝔸 P L)

theorem proof_labOf_split_inr {o : Res 𝔸 ((Y ⊕ X) × P)} {k : Res 𝔸 (X × P)} (h : split o = Sum.inr k) :
    labOf δ k = labOf δ o := by
  induction o using Res.ind with
  | h B ep =>
    obtain ⟨e, p⟩ := ep
    cases e with
    | inl y => exact absurd ((proof_split_mk_inl B y p).symm.trans h) Sum.inl_ne_inr
    | inr x =>
      obtain rfl : Res.mk B (x, p) = k := Sum.inr.inj h
      rfl

variable {δ}

theorem proof_body_img {f : X → P → NObs 𝔸 P L (Y ⊕ X)} {t : Res 𝔸 (X × P) → Res 𝔸 (X × P)}
    {v : Res 𝔸 (Y × P) → Res 𝔸 (Y × P)} {w : Res 𝔸 ((Y ⊕ X) × P) → Res 𝔸 ((Y ⊕ X) × P)}
    {u : Res 𝔸 L → Res 𝔸 L} {k : Res 𝔸 (X × P)} (h : ext f (t k) = Obs.img w u (ext f k))
    (hs : ∀ o, split (w o) = Sum.map v t (split o)) :
    body f (t k) = Obs.img (Sum.map v t) u (body f k) := by
  unfold body
  rw [h]
  refine Obs.ext' (fun m e => ?_) (fun d => Iff.rfl) Iff.rfl
  constructor
  · rintro ⟨_, ⟨o, ho, rfl⟩, rfl⟩
    exact ⟨split o, ⟨o, ho, rfl⟩, (hs o).symm⟩
  · rintro ⟨_, ⟨o, ho, rfl⟩, rfl⟩
    exact ⟨w o, ⟨o, ho, rfl⟩, hs o⟩

theorem proof_body_kept {s : Finset 𝔸} {f : X → P → NObs 𝔸 P L (Y ⊕ X)} (hf : NSupp s f)
    (hk : Kept δ f) (k : Res 𝔸 (X × P)) (m : Mark) (k' : Res 𝔸 (X × P))
    (h : (m, Sum.inr k') ∈ (body f k).ex) (hm : m.moved = false) (d : Res 𝔸 L)
    (hd : labK δ d k) : labK δ d k' := by
  obtain ⟨B, ⟨x, p⟩, rfl, hB⟩ := Res.exists_rep_disjoint k s
  obtain ⟨o, ho, hsp⟩ := h
  rw [ext_mk hf hB] at ho
  obtain ⟨o', ho', rfl⟩ := ho
  show d = labOf δ k'
  rw [hd, proof_labOf_split_inr δ hsp]
  show Res.mk B (δ.dv p) = labOf δ (Res.nu B o')
  unfold labOf
  rw [rmap_nu]
  have := hk x p m o' ho' hm
  unfold labOf at this
  rw [this, Res.nu_mk, Finset.union_empty]

theorem proof_ndagger_nu {s : Finset 𝔸} {f : X → P → NObs 𝔸 P L (Y ⊕ X)} (hf : NSupp s f)
    (hk : Kept δ f) {B : Finset 𝔸} (hB : Disjoint B s) (k : Res 𝔸 (X × P)) :
    Obs.dagger (labK δ) (body f) (Res.nu B k) = nuO B (Obs.dagger (labK δ) (body f) k) := by
  refine Obs.dagger_img (t := Res.nu B) (v := Res.nu B) (u := Res.nu B)
    (fun k => proof_body_img (ext_nu hf hB k) (proof_split_nu B)) ?_ ?_ (proof_body_kept hf hk) k
  · intro d k hd
    show Res.nu B d = labOf δ (Res.nu B k)
    rw [hd]
    exact (rmap_nu _ _ B k).symm
  · intro d' k hd
    exact ⟨labOf δ k, hd.trans (rmap_nu _ _ B k) |>.symm, rfl⟩

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem proof_inv_fixes {π : FinPerm 𝔸} {s : Finset 𝔸} (hπ : ∀ a ∈ s, π a = a) :
    ∀ a ∈ s, π⁻¹ a = a := fun a ha => by
  conv_lhs => rw [← hπ a ha]
  exact FinPerm.inv_apply_self π a

theorem proof_ext_smul {s : Finset 𝔸} {f : X → P → NObs 𝔸 P L Y} (hf : NSupp s f) {π : FinPerm 𝔸}
    (hπ : ∀ a ∈ s, π a = a) (k : Res 𝔸 (X × P)) :
    ext f (π • k) = Obs.img (fun o => π • o) (fun d => π • d) (ext f k) := by
  have h1 := (hf.ext k).1 π hπ
  have h2 := (hf.ext (π • k)).1 π⁻¹ (proof_inv_fixes hπ)
  rw [inv_smul_smul] at h2
  refine Obs.ext' (fun m o => ?_) (fun d => ?_) ⟨fun hi => h2.2.2 hi, fun hi => h1.2.2 hi⟩
  · constructor
    · exact fun ho => ⟨π⁻¹ • o, h2.1 m o ho, smul_inv_smul π o⟩
    · rintro ⟨o', ho', rfl⟩
      exact h1.1 m o' ho'
  · constructor
    · exact fun hd => ⟨π⁻¹ • d, h2.2.1 d hd, smul_inv_smul π d⟩
    · rintro ⟨d', hd', rfl⟩
      exact h1.2.1 d' hd'

theorem proof_ndagger_smul {s : Finset 𝔸} {f : X → P → NObs 𝔸 P L (Y ⊕ X)} (hf : NSupp s f)
    (hk : Kept δ f) {π : FinPerm 𝔸} (hπ : ∀ a ∈ s, π a = a) (k : Res 𝔸 (X × P)) :
    Obs.dagger (labK δ) (body f) (π • k) =
      Obs.img (fun o => π • o) (fun d => π • d) (Obs.dagger (labK δ) (body f) k) := by
  refine Obs.dagger_img (t := fun k => π • k) (v := fun o => π • o) (u := fun d => π • d)
    (fun k => proof_body_img (proof_ext_smul hf hπ k) (proof_split_smul π)) ?_ ?_ (proof_body_kept hf hk) k
  · intro d k hd
    show π • d = labOf δ (π • k)
    rw [hd]
    exact proof_smul_rmap _ _ π k
  · intro d' k hd
    exact ⟨labOf δ k, (hd.trans (proof_smul_rmap _ _ π k).symm).symm, rfl⟩

theorem proof_reach_supp {s : Finset 𝔸} {f : X → P → NObs 𝔸 P L (Y ⊕ X)} (hf : NSupp s f) {m : Mark}
    {k k' : Res 𝔸 (X × P)} (h : Obs.Reach (body f) m k k') : supp k' ⊆ s ∪ supp k := by
  induction h with
  | refl => exact Finset.subset_union_right
  | head hr _ ih =>
    obtain ⟨o, ho, hsp⟩ := hr
    have h1 := (hf.ext _).2.1 _ o ho
    rw [← proof_supp_of_split_inr hsp] at h1
    exact ih.trans (Finset.union_subset Finset.subset_union_left h1)

theorem NSupp.proof_ndagger {s : Finset 𝔸} {f : X → P → NObs 𝔸 P L (Y ⊕ X)} (hf : NSupp s f)
    (hk : Kept δ f) : NSupp s fun x p => ndagger δ f x p := by
  have hsm : ∀ (π : FinPerm 𝔸) (x : X) (p : P),
      π • Res.mk (∅ : Finset 𝔸) (x, p) = Res.mk ∅ (π • x, π • p) := fun π x p => by
    rw [Res.smul_mk, Finset.map_empty]
    rfl
  have hk₀ : ∀ (x : X) (p : P), s ∪ supp (Res.mk (∅ : Finset 𝔸) (x, p)) ⊆ s ∪ (supp x ∪ supp p) :=
    fun x p => by
      rw [Res.supp_mk, supp_prod]
      exact Finset.union_subset_union_right Finset.sdiff_subset
  refine ⟨fun π hπ x p m o ho => ?_, fun π hπ x p d hd => ?_, fun π hπ x p hi => ?_,
    fun x p m o ho => ?_, fun x p d hd => ?_⟩
  · show (m, π • o) ∈ (Obs.dagger (labK δ) (body f) (Res.mk ∅ (π • x, π • p))).ex
    rw [← hsm, proof_ndagger_smul hf hk hπ]
    exact ⟨o, ho, rfl⟩
  · show π • d ∈ (Obs.dagger (labK δ) (body f) (Res.mk ∅ (π • x, π • p))).dead
    rw [← hsm, proof_ndagger_smul hf hk hπ]
    exact ⟨d, hd, rfl⟩
  · show (Obs.dagger (labK δ) (body f) (Res.mk ∅ (π • x, π • p))).inf
    rw [← hsm, proof_ndagger_smul hf hk hπ]
    exact hi
  · obtain ⟨a, k₁, b, hr, ⟨o', ho', hsp⟩, -⟩ := Obs.mem_dagger_ex.1 ho
    have h1 := (hf.ext k₁).2.1 b o' ho'
    rw [← proof_supp_of_split_inl hsp] at h1
    exact (h1.trans (Finset.union_subset Finset.subset_union_left (proof_reach_supp hf hr))).trans
      (hk₀ x p)
  · obtain ⟨a, k₁, hr, hd | hs⟩ := Obs.mem_dagger_dead.1 hd
    · exact (((hf.ext k₁).2.2 d hd).trans
        (Finset.union_subset Finset.subset_union_left (proof_reach_supp hf hr))).trans (hk₀ x p)
    · have e : d = labOf δ k₁ := hs.unfold.1
      rw [e]
      exact ((proof_supp_rmap_subset _ _ k₁).trans (proof_reach_supp hf hr)).trans (hk₀ x p)

theorem proof_ext_ndagger {s : Finset 𝔸} {f : X → P → NObs 𝔸 P L (Y ⊕ X)} (hf : NSupp s f)
    (hk : Kept δ f) (k : Res 𝔸 (X × P)) :
    ext (fun x p => ndagger δ f x p) k = Obs.dagger (labK δ) (body f) k := by
  obtain ⟨B, ⟨x, p⟩, rfl, hB⟩ := Res.exists_rep_disjoint k s
  rw [ext_mk (hf.proof_ndagger hk) hB]
  show nuO B (Obs.dagger (labK δ) (body f) (Res.mk ∅ (x, p))) = _
  rw [← proof_ndagger_nu hf hk hB, Res.nu_mk, Finset.union_empty]

variable {Z : Type*} [Nominal 𝔸 Z]

theorem NSupp.proof_elim {s t : Finset 𝔸} {g₁ : Y → P → NObs 𝔸 P L Z} {g₂ : X → P → NObs 𝔸 P L Z}
    (h₁ : NSupp s g₁) (h₂ : NSupp t g₂) : NSupp (s ∪ t) (Sum.elim g₁ g₂) := by
  have h₁' := h₁.mono (Finset.subset_union_left (s₂ := t))
  have h₂' := h₂.mono (Finset.subset_union_right (s₁ := s))
  refine ⟨fun π hπ e p m o ho => ?_, fun π hπ e p d hd => ?_, fun π hπ e p hi => ?_,
    fun e p m o ho => ?_, fun e p d hd => ?_⟩
  · cases e with
    | inl y => exact h₁'.ex π hπ y p m o ho
    | inr x => exact h₂'.ex π hπ x p m o ho
  · cases e with
    | inl y => exact h₁'.dead π hπ y p d hd
    | inr x => exact h₂'.dead π hπ x p d hd
  · cases e with
    | inl y => exact h₁'.inf π hπ y p hi
    | inr x => exact h₂'.inf π hπ x p hi
  · cases e with
    | inl y => rw [supp_inl]; exact h₁'.supp_ex y p m o ho
    | inr x => rw [supp_inr]; exact h₂'.supp_ex x p m o ho
  · cases e with
    | inl y => rw [supp_inl]; exact h₁'.supp_dead y p d hd
    | inr x => rw [supp_inr]; exact h₂'.supp_dead x p d hd

theorem proof_ext_elim {s t : Finset 𝔸} {g₁ : Y → P → NObs 𝔸 P L Z} {g₂ : X → P → NObs 𝔸 P L Z}
    (h₁ : NSupp s g₁) (h₂ : NSupp t g₂) (o : Res 𝔸 ((Y ⊕ X) × P)) :
    ext (Sum.elim g₁ g₂) o = Sum.elim (ext g₁) (ext g₂) (split o) := by
  obtain ⟨B, ⟨e, p⟩, rfl, hB⟩ := Res.exists_rep_disjoint o (s ∪ t)
  have hBs : Disjoint B s := Finset.disjoint_of_subset_right Finset.subset_union_left hB
  have hBt : Disjoint B t := Finset.disjoint_of_subset_right Finset.subset_union_right hB
  rw [ext_mk (h₁.proof_elim h₂) hB]
  cases e with
  | inl y => exact (ext_mk h₁ hBs y p).symm
  | inr x => exact (ext_mk h₂ hBt x p).symm

theorem proof_ndagger_fix {s : Finset 𝔸} {f : X → P → NObs 𝔸 P L (Y ⊕ X)} (hf : NSupp s f)
    (hk : Kept δ f) (x : X) (p : P) :
    ndagger δ f x p = nbind (f x) (Sum.elim nret fun x p => ndagger δ f x p) p := by
  show Obs.dagger (labK δ) (body f) (Res.mk ∅ (x, p)) = Obs.bind (f x p) (ext _)
  rw [Obs.dagger_fix]
  show Obs.bind (Obs.map split (ext f (Res.mk ∅ (x, p)))) _ = _
  rw [Obs.bind_map, ext_mk hf (Finset.disjoint_empty_left s), nuO_empty]
  congr 1
  funext o
  rw [proof_ext_elim nsupp_nret (hf.proof_ndagger hk), funext ext_nret, funext (proof_ext_ndagger hf hk)]

end SSA.Seg
