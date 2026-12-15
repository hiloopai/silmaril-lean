module

public import Silmaril.SSA.Krishnaswami.Seg.NamesLaws.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/NamesLaws.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe a

namespace SSA.Seg

open Nom

variable {𝔸 : Type a} [DecidableEq 𝔸] [Infinite 𝔸]
  {P : Type*} [Nominal 𝔸 P] {L : Type*} [Nominal 𝔸 L]
  {X : Type*} [Nominal 𝔸 X] {Y : Type*} [Nominal 𝔸 Y] {Z : Type*} [Nominal 𝔸 Z]

theorem NSupp.proof_comp {s s' : Finset 𝔸} {f : X → P → NObs 𝔸 P L Y} {t : Z → X} (hf : NSupp s f)
    (ht : ∀ π : FinPerm 𝔸, (∀ a ∈ s', π a = a) → ∀ z, π • t z = t (π • z)) :
    NSupp (s ∪ s') fun z p => f (t z) p where
  ex π hπ z p m o ho := by
    rw [← ht π (fun a ha => hπ a (Finset.mem_union_right _ ha)) z]
    exact hf.ex π (fun a ha => hπ a (Finset.mem_union_left _ ha)) (t z) p m o ho
  dead π hπ z p d hd := by
    rw [← ht π (fun a ha => hπ a (Finset.mem_union_right _ ha)) z]
    exact hf.dead π (fun a ha => hπ a (Finset.mem_union_left _ ha)) (t z) p d hd
  inf π hπ z p hi := by
    rw [← ht π (fun a ha => hπ a (Finset.mem_union_right _ ha)) z]
    exact hf.inf π (fun a ha => hπ a (Finset.mem_union_left _ ha)) (t z) p hi
  supp_ex z p m o ho := by
    intro a ha
    have h1 : a ∈ supp (t z) → a ∈ s' ∨ a ∈ supp z := fun h =>
      Finset.mem_union.1 (supp_apply_subset ht z h)
    have h2 := hf.supp_ex (t z) p m o ho ha
    simp only [Finset.mem_union] at h2 ⊢
    tauto
  supp_dead z p d hd := by
    intro a ha
    have h1 : a ∈ supp (t z) → a ∈ s' ∨ a ∈ supp z := fun h =>
      Finset.mem_union.1 (supp_apply_subset ht z h)
    have h2 := hf.supp_dead (t z) p d hd ha
    simp only [Finset.mem_union] at h2 ⊢
    tauto

theorem proof_nsupp_nret_comp {s : Finset 𝔸} {t : Z → X}
    (ht : ∀ π : FinPerm 𝔸, (∀ a ∈ s, π a = a) → ∀ z, π • t z = t (π • z)) :
    NSupp s fun z p => (nret (t z) p : NObs 𝔸 P L X) :=
  (nsupp_nret.proof_comp ht).mono (by rw [Finset.empty_union])

theorem proof_ext_nret_comp {s : Finset 𝔸} {t : Z → X}
    (ht : ∀ π : FinPerm 𝔸, (∀ a ∈ s, π a = a) → ∀ z, π • t z = t (π • z)) {B : Finset 𝔸}
    (hB : Disjoint B s) (z : Z) (p : P) :
    ext (fun z p => (nret (t z) p : NObs 𝔸 P L X)) (Res.mk B (z, p)) =
      Obs.ret (Res.mk B (t z, p)) := by
  rw [ext_mk (proof_nsupp_nret_comp ht) hB]
  show nuO B (Obs.ret (Res.mk ∅ (t z, p))) = _
  rw [nuO_ret, Res.nu_mk, Finset.union_empty]

theorem Obs.proof_ret_inj {E : Type*} {A : Type*} {x y : A} (h : (Obs.ret x : Obs E A) = Obs.ret y) :
    x = y := by
  have h1 : ((1 : Mark), x) ∈ (Obs.ret x : Obs E A).ex := Obs.mem_ret_ex.2 ⟨rfl, rfl⟩
  rw [h] at h1
  exact (Obs.mem_ret_ex.1 h1).2

theorem proof_kmap_mk {s : Finset 𝔸} {t : Z → X}
    (ht : ∀ π : FinPerm 𝔸, (∀ a ∈ s, π a = a) → ∀ z, π • t z = t (π • z)) {B : Finset 𝔸}
    (hB : Disjoint B s) (z : Z) (p : P) : kmap s t (Res.mk B (z, p)) = Res.mk B (t z, p) := by
  have h := Classical.choose_spec
    (Classical.choose_spec (Res.exists_rep_disjoint (Res.mk B (z, p)) s))
  have e : (Obs.ret (kmap s t (Res.mk B (z, p))) : NObs 𝔸 P P X) = Obs.ret (Res.mk B (t z, p)) :=
    (proof_ext_nret_comp ht h.2 _ _).symm.trans
      ((congrArg (ext fun z p => (nret (t z) p : NObs 𝔸 P P X)) h.1.symm).trans
        (proof_ext_nret_comp ht hB z p))
  exact Obs.proof_ret_inj e

theorem proof_ext_kmap {s : Finset 𝔸} {t : Z → X}
    (ht : ∀ π : FinPerm 𝔸, (∀ a ∈ s, π a = a) → ∀ z, π • t z = t (π • z))
    (k : Res 𝔸 (Z × P)) :
    ext (fun z p => (nret (t z) p : NObs 𝔸 P L X)) k = Obs.ret (kmap s t k) := by
  obtain ⟨B, ⟨z, p⟩, rfl, hB⟩ := Res.exists_rep_disjoint k s
  rw [proof_ext_nret_comp ht hB, proof_kmap_mk ht hB]

theorem proof_ext_comp {s s' : Finset 𝔸} {f : X → P → NObs 𝔸 P L Y} {t : Z → X} (hf : NSupp s f)
    (ht : ∀ π : FinPerm 𝔸, (∀ a ∈ s', π a = a) → ∀ z, π • t z = t (π • z))
    (k : Res 𝔸 (Z × P)) : ext (fun z p => f (t z) p) k = ext f (kmap s' t k) := by
  obtain ⟨B, ⟨z, p⟩, rfl, hB⟩ := Res.exists_rep_disjoint k (s ∪ s')
  have hBs : Disjoint B s := Finset.disjoint_of_subset_right Finset.subset_union_left hB
  have hBs' : Disjoint B s' := Finset.disjoint_of_subset_right Finset.subset_union_right hB
  rw [ext_mk (hf.proof_comp ht) hB, proof_kmap_mk ht hBs', ext_mk hf hBs]

variable (δ : DeadAt 𝔸 P L)

theorem proof_labOf_kmap {s : Finset 𝔸} {t : Z → X}
    (ht : ∀ π : FinPerm 𝔸, (∀ a ∈ s, π a = a) → ∀ z, π • t z = t (π • z))
    (k : Res 𝔸 (Z × P)) : labOf δ (kmap s t k) = labOf δ k := by
  obtain ⟨B, ⟨z, p⟩, rfl, hB⟩ := Res.exists_rep_disjoint k s
  rw [proof_kmap_mk ht hB]
  rfl

theorem proof_split_kmap_inl (k : Res 𝔸 (Y × P)) :
    split (kmap ∅ (Sum.inl : Y → Y ⊕ X) k) = Sum.inl k := by
  induction k using Res.ind with
  | h B yp =>
    obtain ⟨y, p⟩ := yp
    rw [proof_kmap_mk (fun _ _ _ => rfl) (Finset.disjoint_empty_right B)]
    rfl

theorem proof_split_kmap_inr {s : Finset 𝔸} {t : Z → X}
    (ht : ∀ π : FinPerm 𝔸, (∀ a ∈ s, π a = a) → ∀ z, π • t z = t (π • z))
    (k : Res 𝔸 (Z × P)) :
    split (kmap s (fun z => (Sum.inr (t z) : Y ⊕ X)) k) = Sum.inr (kmap s t k) := by
  obtain ⟨B, ⟨z, p⟩, rfl, hB⟩ := Res.exists_rep_disjoint k s
  rw [proof_kmap_mk ht hB, proof_kmap_mk (t := fun z => (Sum.inr (t z) : Y ⊕ X))
    (fun π hπ z => congrArg Sum.inr (ht π hπ z)) hB]
  rfl

theorem proof_labOf_split_inl {o : Res 𝔸 ((Y ⊕ X) × P)} {k : Res 𝔸 (Y × P)} (h : split o = Sum.inl k) :
    labOf δ k = labOf δ o := by
  induction o using Res.ind with
  | h B ep =>
    obtain ⟨e, p⟩ := ep
    cases e with
    | inl y =>
      obtain rfl : Res.mk B (y, p) = k := Sum.inl.inj h
      rfl
    | inr x => exact absurd ((split_mk_inr B x p).symm.trans h) Sum.inr_ne_inl

variable {δ}

theorem proof_ext_kept {s : Finset 𝔸} {f : X → P → NObs 𝔸 P L Y} (hf : NSupp s f) (hk : Kept δ f)
    (k : Res 𝔸 (X × P)) (m : Mark) (o : Res 𝔸 (Y × P)) (h : (m, o) ∈ (ext f k).ex)
    (hm : m.moved = false) : labOf δ o = labOf δ k := by
  obtain ⟨B, ⟨x, p⟩, rfl, hB⟩ := Res.exists_rep_disjoint k s
  rw [ext_mk hf hB] at h
  obtain ⟨o', ho', rfl⟩ := h
  have h1 := hk x p m o' ho' hm
  unfold labOf at h1 ⊢
  rw [rmap_nu, h1, Res.nu_mk, Finset.union_empty]
  rfl

theorem proof_kept_bind {s : Finset 𝔸} {A : NObs 𝔸 P L X} {d : Res 𝔸 L} {g : X → P → NObs 𝔸 P L Y}
    (hA : ∀ m o, (m, o) ∈ A.ex → m.moved = false → labOf δ o = d) (hg : NSupp s g)
    (hk : Kept δ g) (m : Mark) (o : Res 𝔸 (Y × P)) (h : (m, o) ∈ (Obs.bind A (ext g)).ex)
    (hm : m.moved = false) : labOf δ o = d := by
  obtain ⟨m₁, o₁, m₂, h1, h2, rfl⟩ := h
  have hm' : m₁.moved = false ∧ m₂.moved = false := by simpa using hm
  rw [proof_ext_kept hg hk o₁ m₂ o h2 hm'.2]
  exact hA m₁ o₁ h1 hm'.1

theorem proof_reach_kept {s : Finset 𝔸} {f : X → P → NObs 𝔸 P L (Y ⊕ X)} (hf : NSupp s f)
    (hk : Kept δ f) {m : Mark} {k k' : Res 𝔸 (X × P)} (h : Obs.Reach (body f) m k k')
    (hm : m.moved = false) : labOf δ k' = labOf δ k := by
  induction h with
  | refl => rfl
  | head hr _ ih =>
    have hm' := hm
    simp only [Mark.moved_mul, Bool.or_eq_false_iff] at hm'
    obtain ⟨o, ho, hsp⟩ := hr
    rw [ih hm'.2, labOf_split_inr δ hsp, proof_ext_kept hf hk _ _ o ho hm'.1]

theorem Kept.proof_ndagger {s : Finset 𝔸} {f : X → P → NObs 𝔸 P L (Y ⊕ X)} (hf : NSupp s f)
    (hk : Kept δ f) : Kept δ fun x p => ndagger δ f x p := by
  intro x p m o ho hm
  obtain ⟨a, k₁, b, hr, ⟨o', ho', hsp⟩, rfl⟩ := Obs.mem_dagger_ex.1 ho
  have hm' : a.moved = false ∧ b.moved = false := by simpa using hm
  rw [proof_labOf_split_inl δ hsp, proof_ext_kept hf hk k₁ b o' ho' hm'.2, proof_reach_kept hf hk hr hm'.1]
  rfl

theorem proof_nsupp_inl : NSupp (∅ : Finset 𝔸) fun (y : Y) (p : P) =>
    (nret (Sum.inl y) p : NObs 𝔸 P L (Y ⊕ X)) :=
  proof_nsupp_nret_comp fun _ _ _ => rfl

theorem proof_nsupp_inr : NSupp (∅ : Finset 𝔸) fun (x : X) (p : P) =>
    (nret (Sum.inr x) p : NObs 𝔸 P L (Y ⊕ X)) :=
  proof_nsupp_nret_comp fun _ _ _ => rfl

theorem proof_map_split_inl (k : Res 𝔸 (Y × P)) :
    Obs.map split (ext (fun (y : Y) (p : P) => (nret (Sum.inl y) p : NObs 𝔸 P L (Y ⊕ X))) k) =
      Obs.ret (Sum.inl k) := by
  rw [proof_ext_kmap (s := ∅) (fun _ _ _ => rfl), Obs.map_ret, proof_split_kmap_inl]

theorem proof_map_split_inr {s : Finset 𝔸} {t : Z → X}
    (ht : ∀ π : FinPerm 𝔸, (∀ a ∈ s, π a = a) → ∀ z, π • t z = t (π • z))
    (k : Res 𝔸 (Z × P)) :
    Obs.map split (ext (fun (z : Z) (p : P) => (nret (Sum.inr (t z)) p : NObs 𝔸 P L (Y ⊕ X))) k) =
      Obs.ret (Sum.inr (kmap s t k)) := by
  rw [proof_ext_kmap (t := fun z => (Sum.inr (t z) : Y ⊕ X))
    (fun π hπ z => congrArg Sum.inr (ht π hπ z)), Obs.map_ret, proof_split_kmap_inr ht]

theorem proof_kmap_id (k : Res 𝔸 (X × P)) : kmap ∅ (fun x : X => x) k = k := by
  induction k using Res.ind with
  | h B xp =>
    obtain ⟨x, p⟩ := xp
    exact proof_kmap_mk (fun _ _ _ => rfl) (Finset.disjoint_empty_right B) x p

theorem proof_body_nnat {s t : Finset 𝔸} {f : X → P → NObs 𝔸 P L (Y ⊕ X)}
    {g : Y → P → NObs 𝔸 P L Z} (hf : NSupp s f) (hg : NSupp t g) :
    body (nnat f g) = Obs.natBody (body f) (ext g) := by
  funext k
  have h1 := hg.nbind (proof_nsupp_inl (X := X) (L := L) (P := P) (Y := Z))
  unfold body Obs.natBody nnat
  rw [ext_nbind hf (h1.elim proof_nsupp_inr), Obs.map_bind, Obs.bind_map]
  congr 1
  funext o
  rw [ext_elim h1 proof_nsupp_inr]
  generalize split o = e
  cases e with
  | inl k' =>
    show Obs.map split (ext (fun y p => nbind (g y) (fun z p => nret (Sum.inl z) p) p) k') =
      Obs.bind (ext g k') fun y' => Obs.ret (Sum.inl y')
    rw [ext_nbind hg proof_nsupp_inl, Obs.map_bind]
    congr 1
    funext o'
    exact proof_map_split_inl o'
  | inr k' =>
    have h2 := proof_map_split_inr (L := L) (Y := Z) (t := fun x : X => x) (s := ∅)
      (fun _ _ _ => rfl) k'
    rw [proof_kmap_id] at h2
    exact h2

theorem proof_body_nmerge {s : Finset 𝔸} {f : X → P → NObs 𝔸 P L ((Y ⊕ X) ⊕ X)} (hf : NSupp s f) :
    body (nmerge f) =
      Obs.mergeBody fun k => Obs.map (Sum.map split fun k' => k') (body f k) := by
  funext k
  rw [Obs.mergeBody_eq]
  unfold body nmerge
  rw [ext_nbind hf (nsupp_nret.elim proof_nsupp_inr), Obs.map_bind, Obs.map_map, Obs.map_map,
    ← Obs.bind_ret_eq_map]
  congr 1
  funext o
  rw [ext_elim nsupp_nret proof_nsupp_inr]
  generalize split o = e
  cases e with
  | inl o' =>
    show Obs.map split (ext nret o') = Obs.ret (split o')
    rw [ext_nret, Obs.map_ret]
  | inr k' =>
    have h2 := proof_map_split_inr (L := L) (Y := Y) (t := fun x : X => x) (s := ∅)
      (fun _ _ _ => rfl) k'
    rw [proof_kmap_id] at h2
    exact h2

theorem proof_ndagger_codiag {s : Finset 𝔸} {f : X → P → NObs 𝔸 P L ((Y ⊕ X) ⊕ X)} (hf : NSupp s f)
    (hk : Kept δ f) (x : X) (p : P) :
    ndagger δ (fun x p => ndagger δ f x p) x p = ndagger δ (nmerge f) x p := by
  have hb : body (fun x p => ndagger δ f x p) =
      Obs.dagger (labK δ) fun k => Obs.map (Sum.map split fun k' => k') (body f k) := by
    funext k
    show Obs.map split (ext (fun x p => ndagger δ f x p) k) = _
    rw [ext_ndagger hf hk]
    exact Obs.dagger_map _ _ split k
  show Obs.dagger (labK δ) (body fun x p => ndagger δ f x p) (Res.mk ∅ (x, p)) =
    Obs.dagger (labK δ) (body (nmerge f)) (Res.mk ∅ (x, p))
  rw [hb, proof_body_nmerge hf]
  refine Obs.dagger_codiag (labK δ) _ ?_ _
  rintro k m k' ⟨e, he, h2⟩ hm d hd
  cases e with
  | inl o => exact absurd h2 (by simp)
  | inr k'' =>
    obtain rfl : k'' = k' := Sum.inr.inj h2
    exact body_kept hf hk k m k'' he hm d hd

theorem proof_ndagger_unif {s s' s'' : Finset 𝔸} {f : X → P → NObs 𝔸 P L (Y ⊕ X)}
    {g : Z → P → NObs 𝔸 P L (Y ⊕ Z)} {t : Z → X} (hf : NSupp s f) (hg : NSupp s' g)
    (ht : ∀ π : FinPerm 𝔸, (∀ a ∈ s'', π a = a) → ∀ z, π • t z = t (π • z))
    (h : ∀ z p, f (t z) p = nbind (g z)
      (Sum.elim (fun y p => nret (Sum.inl y) p) fun z' p => nret (Sum.inr (t z')) p) p)
    (z : Z) (p : P) : ndagger δ f (t z) p = ndagger δ g z p := by
  show Obs.dagger (labK δ) (body f) (Res.mk ∅ (t z, p)) =
    Obs.dagger (labK δ) (body g) (Res.mk ∅ (z, p))
  rw [← proof_kmap_mk ht (Finset.disjoint_empty_left s'') z p]
  refine Obs.dagger_unif (labK δ) (labK δ) (body f) (body g) (kmap s'' t) (fun d k => ?_)
    (fun k => ?_) _
  · show d = labOf δ (kmap s'' t k) ↔ d = labOf δ k
    rw [proof_labOf_kmap δ ht]
  · have hinr : NSupp s'' fun (z : Z) (p : P) =>
        (nret (Sum.inr (t z)) p : NObs 𝔸 P L (Y ⊕ X)) :=
      proof_nsupp_nret_comp (t := fun z => (Sum.inr (t z) : Y ⊕ X))
        fun π hπ z => congrArg Sum.inr (ht π hπ z)
    have e : (fun z p => f (t z) p) = fun z p => nbind (g z)
        (Sum.elim (fun y p => nret (Sum.inl y) p) fun z' p => nret (Sum.inr (t z')) p) p :=
      funext fun z => funext fun p => h z p
    unfold body
    rw [← proof_ext_comp hf ht k, e, ext_nbind hg (proof_nsupp_inl.elim hinr), Obs.map_bind, Obs.bind_map]
    congr 1
    funext o
    rw [ext_elim proof_nsupp_inl hinr]
    generalize split o = e'
    cases e' with
    | inl k' => exact proof_map_split_inl k'
    | inr k' => exact proof_map_split_inr ht k'

end SSA.Seg
