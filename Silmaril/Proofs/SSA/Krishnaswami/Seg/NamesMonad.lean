module

public import Silmaril.SSA.Krishnaswami.Seg.NamesMonad.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/NamesMonad.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe a u p l

namespace SSA.Seg

open Nom

variable {𝔸 : Type a} [DecidableEq 𝔸] [Infinite 𝔸]
  {P : Type p} [Nominal 𝔸 P] {L : Type l} [Nominal 𝔸 L]

section Param

variable {X : Type*} [Nominal 𝔸 X] {Y : Type*} [Nominal 𝔸 Y] {Z : Type*} [Nominal 𝔸 Z]

theorem proof_ext_param {t : Finset 𝔸} {g : X → Y → P → NObs 𝔸 P L Z}
    (hg : NSupp t fun (q : X × Y) p => g q.1 q.2 p) {π : FinPerm 𝔸} (hπ : ∀ a ∈ t, π a = a)
    (x : X) (k : Res 𝔸 (Y × P)) :
    (∀ m o, (m, o) ∈ (ext (g x) k).ex → (m, π • o) ∈ (ext (g (π • x)) (π • k)).ex) ∧
    (∀ d, d ∈ (ext (g x) k).dead → π • d ∈ (ext (g (π • x)) (π • k)).dead) ∧
    ((ext (g x) k).inf → (ext (g (π • x)) (π • k)).inf) := by
  obtain ⟨C, ⟨y, q⟩, rfl, hC⟩ := Res.exists_rep_disjoint k (t ∪ supp x)
  have hC' : Disjoint (C.map π.toEmbedding) (t ∪ supp (π • x)) := by
    refine Finset.disjoint_left.2 fun a ha hs => ?_
    rw [FinPerm.mem_map] at ha
    rcases Finset.mem_union.1 hs with h | h
    · rw [inv_fixes hπ a h] at ha
      exact Finset.disjoint_left.1 hC ha (Finset.mem_union_left _ h)
    · exact Finset.disjoint_left.1 hC ha (Finset.mem_union_right _ (supp_smul_subset h))
  have e : π • Res.mk C (y, q) = Res.mk (C.map π.toEmbedding) (π • y, π • q) := rfl
  rw [e, ext_mk (hg.param x) hC, ext_mk (hg.param (π • x)) hC']
  refine ⟨?_, ?_, hg.inf π hπ (x, y) q⟩
  · rintro m _ ⟨o, ho, rfl⟩
    exact ⟨π • o, hg.ex π hπ (x, y) q m o ho, (smul_nu π C o).symm⟩
  · rintro _ ⟨d₀, hd, rfl⟩
    exact ⟨π • d₀, hg.dead π hπ (x, y) q d₀ hd, (smul_nu π C d₀).symm⟩

theorem NSupp.proof_nbind_param {s t : Finset 𝔸} {f : X → P → NObs 𝔸 P L Y}
    {g : X → Y → P → NObs 𝔸 P L Z} (hf : NSupp s f)
    (hg : NSupp t fun (q : X × Y) p => g q.1 q.2 p) :
    NSupp (s ∪ t) fun x p => SSA.Seg.nbind (f x) (g x) p where
  ex π hπ x p m o ho := by
    obtain ⟨m₁, o₁, m₂, h1, h2, rfl⟩ := ho
    exact ⟨m₁, π • o₁, m₂, hf.ex π (fun a ha => hπ a (Finset.mem_union_left _ ha)) x p m₁ o₁ h1,
      (proof_ext_param hg (fun a ha => hπ a (Finset.mem_union_right _ ha)) x o₁).1 m₂ o h2, rfl⟩
  dead π hπ x p d hd := by
    rcases hd with hd | ⟨m, o, h1, h2⟩
    · exact Or.inl (hf.dead π (fun a ha => hπ a (Finset.mem_union_left _ ha)) x p d hd)
    · exact Or.inr ⟨m, π • o, hf.ex π (fun a ha => hπ a (Finset.mem_union_left _ ha)) x p m o h1,
        (proof_ext_param hg (fun a ha => hπ a (Finset.mem_union_right _ ha)) x o).2.1 d h2⟩
  inf π hπ x p hi := by
    rcases hi with hi | ⟨m, o, h1, h2⟩
    · exact Or.inl (hf.inf π (fun a ha => hπ a (Finset.mem_union_left _ ha)) x p hi)
    · exact Or.inr ⟨m, π • o, hf.ex π (fun a ha => hπ a (Finset.mem_union_left _ ha)) x p m o h1,
        (proof_ext_param hg (fun a ha => hπ a (Finset.mem_union_right _ ha)) x o).2.2 h2⟩
  supp_ex x p m o ho := by
    obtain ⟨m₁, o₁, m₂, h1, h2, rfl⟩ := ho
    intro a ha
    have h3 := ((hg.param x).ext o₁).2.1 m₂ o h2 ha
    have h4 : a ∈ supp o₁ → a ∈ s ∪ (supp x ∪ supp p) := fun h => hf.supp_ex x p m₁ o₁ h1 h
    simp only [Finset.mem_union] at h3 h4 ⊢
    tauto
  supp_dead x p d hd := by
    intro a ha
    rcases hd with hd | ⟨m, o, h1, h2⟩
    · have h3 := hf.supp_dead x p d hd ha
      simp only [Finset.mem_union] at h3 ⊢
      tauto
    · have h3 := ((hg.param x).ext o).2.2 d h2 ha
      have h4 : a ∈ supp o → a ∈ s ∪ (supp x ∪ supp p) := fun h => hf.supp_ex x p m o h1 h
      simp only [Finset.mem_union] at h3 h4 ⊢
      tauto

end Param

variable (δ : DeadAt 𝔸 P L)

namespace NSeg

variable {δ} {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

omit [Nominal 𝔸 X] in
theorem proof_kept_of (f : X → NSeg δ Y) : Kept δ fun x p => (f x).1 p := fun x => (f x).2.kept

theorem proof_fs_val {m : P → NObs 𝔸 P L X} (h : InSeg δ m) : (fs (δ := δ) m).1 = m := by
  have e : fs (δ := δ) m = ⟨m, h⟩ := by
    unfold fs
    exact dite_eq_left_of_eq_true (eq_true h)
  rw [e]

theorem proof_bind_val (m : NSeg δ X) {f : X → NSeg δ Y} (hf : Adm f) :
    (bind m f).1 = nbind m.1 fun x p => (f x).1 p := by
  obtain ⟨s, hs⟩ := m.2.supp
  obtain ⟨t, ht⟩ := hf
  exact proof_fs_val ⟨⟨s ∪ t, hs.nbind ht⟩, fun p =>
    kept_bind (A := m.1 p) (m.2.kept p) ht (proof_kept_of f)⟩

theorem proof_dagger_val {f : X → NSeg δ (Y ⊕ X)} (hf : Adm f) (x : X) :
    (dagger f x).1 = ndagger δ (fun x p => (f x).1 p) x := by
  obtain ⟨s, hs⟩ := hf
  exact proof_fs_val ⟨⟨_, (hs.ndagger (proof_kept_of f)).at x⟩, (Kept.ndagger hs (proof_kept_of f)) x⟩

theorem proof_adm_ret : Adm (ret : X → NSeg δ X) := ⟨∅, nsupp_nret⟩

theorem proof_adm_comp {f : Y → NSeg δ Z} {t : X → Y} (hf : Adm f) (ht : FsFun 𝔸 t) :
    Adm fun x => f (t x) := by
  obtain ⟨s, hs⟩ := hf
  obtain ⟨s', hs'⟩ := ht
  exact ⟨s ∪ s', hs.comp hs'⟩

theorem proof_adm_elim {f : X → NSeg δ Z} {g : Y → NSeg δ Z} (hf : Adm f) (hg : Adm g) :
    Adm (Sum.elim f g) := by
  obtain ⟨s, hs⟩ := hf
  obtain ⟨t, ht⟩ := hg
  have e : (fun e p => (Sum.elim f g e).1 p) =
      Sum.elim (fun x p => (f x).1 p) fun y p => (g y).1 p := by
    funext e
    cases e <;> rfl
  refine ⟨s ∪ t, ?_⟩
  rw [e]
  exact hs.elim ht

theorem proof_adm_param {g : X → Y → NSeg δ Z} (hg : Adm fun q : X × Y => g q.1 q.2) (x : X) :
    Adm (g x) := by
  obtain ⟨t, ht⟩ := hg
  exact ⟨_, NSupp.param (g := fun x y p => (g x y).1 p) ht x⟩

theorem proof_adm_bind {f : X → NSeg δ Y} {g : X → Y → NSeg δ Z} (hf : Adm f)
    (hg : Adm fun q : X × Y => g q.1 q.2) : Adm fun x => bind (f x) (g x) := by
  have e : (fun x p => (bind (f x) (g x)).1 p) =
      fun x p => nbind (f x).1 (fun y p => (g x y).1 p) p := by
    funext x
    rw [proof_bind_val _ (proof_adm_param hg x)]
  obtain ⟨s, hs⟩ := hf
  obtain ⟨t, ht⟩ := hg
  refine ⟨s ∪ t, ?_⟩
  rw [e]
  exact hs.proof_nbind_param (g := fun x y p => (g x y).1 p) ht

theorem proof_adm_bind' {f : X → NSeg δ Y} {g : Y → NSeg δ Z} (hf : Adm f) (hg : Adm g) :
    Adm fun x => bind (f x) g :=
  proof_adm_bind (g := fun _ => g) hf (proof_adm_comp hg FsFun.snd)

theorem proof_adm_dagger {f : X → NSeg δ (Y ⊕ X)} (hf : Adm f) : Adm (dagger f) := by
  have e : (fun x p => (dagger f x).1 p) = fun x p => ndagger δ (fun x p => (f x).1 p) x p := by
    funext x
    rw [proof_dagger_val hf]
  obtain ⟨s, hs⟩ := hf
  refine ⟨s, ?_⟩
  rw [e]
  exact hs.ndagger (proof_kept_of f)

theorem proof_ret_bind (x : X) {f : X → NSeg δ Y} (hf : Adm f) : bind (ret x) f = f x := by
  refine Subtype.ext ?_
  rw [proof_bind_val _ hf]
  obtain ⟨s, hs⟩ := hf
  exact funext fun p => nret_nbind hs x p

theorem proof_bind_assoc (m : NSeg δ X) {f : X → NSeg δ Y} {g : Y → NSeg δ Z} (hf : Adm f)
    (hg : Adm g) : bind (bind m f) g = bind m fun x => bind (f x) g := by
  refine Subtype.ext ?_
  have e : (fun x p => (bind (f x) g).1 p) =
      fun x p => nbind (fun p => (f x).1 p) (fun y p => (g y).1 p) p := by
    funext x
    rw [proof_bind_val _ hg]
  rw [proof_bind_val _ hg, proof_bind_val _ hf, proof_bind_val _ (proof_adm_bind' hf hg), e]
  obtain ⟨s, hs⟩ := hf
  obtain ⟨t, ht⟩ := hg
  exact funext fun p => nbind_assoc m.1 hs ht p

theorem proof_dagger_fix {f : X → NSeg δ (Y ⊕ X)} (x : X) (hf : Adm f) :
    dagger f x = bind (f x) (Sum.elim ret (dagger f)) := by
  refine Subtype.ext ?_
  have e : (fun e p => (Sum.elim ret (dagger f) e).1 p) =
      Sum.elim nret fun x p => ndagger δ (fun x p => (f x).1 p) x p := by
    funext e
    cases e with
    | inl y => rfl
    | inr x => exact funext fun p => congrFun (proof_dagger_val hf x) p
  rw [proof_dagger_val hf, proof_bind_val _ (proof_adm_elim proof_adm_ret (proof_adm_dagger hf)), e]
  obtain ⟨s, hs⟩ := hf
  exact funext fun p => ndagger_fix hs (proof_kept_of f) x p

theorem proof_dagger_nat {f : X → NSeg δ (Y ⊕ X)} {g : Y → NSeg δ Z} (x : X) (hf : Adm f)
    (hg : Adm g) :
    bind (dagger f x) g =
      dagger (fun x => bind (f x)
        (Sum.elim (fun y => bind (g y) fun z => ret (Sum.inl z)) fun x' => ret (Sum.inr x'))) x := by
  refine Subtype.ext ?_
  have hinl : Adm fun z : Z => (ret (Sum.inl z) : NSeg δ (Z ⊕ X)) := proof_adm_comp proof_adm_ret FsFun.inl
  have hinr : Adm fun x : X => (ret (Sum.inr x) : NSeg δ (Z ⊕ X)) := proof_adm_comp proof_adm_ret FsFun.inr
  have hk := proof_adm_elim (proof_adm_bind' hg hinl) hinr
  have e : (fun x p => (bind (f x) (Sum.elim (fun y => bind (g y) fun z => ret (Sum.inl z))
      fun x' => ret (Sum.inr x'))).1 p) =
      nnat (fun x p => (f x).1 p) fun y p => (g y).1 p := by
    have e₀ : (fun e p => (Sum.elim (fun y => bind (g y) fun z => (ret (Sum.inl z) : NSeg δ (Z ⊕ X)))
        (fun x' => ret (Sum.inr x')) e).1 p) =
        Sum.elim (fun y p => nbind (fun p => (g y).1 p) (fun z p => nret (Sum.inl z) p) p)
          fun x' p => nret (Sum.inr x') p := by
      funext e
      cases e with
      | inl y => exact proof_bind_val _ hinl
      | inr x' => rfl
    funext x
    rw [proof_bind_val _ hk, e₀]
    rfl
  rw [proof_bind_val _ hg, proof_dagger_val hf, proof_dagger_val (proof_adm_bind' hf hk), e]
  obtain ⟨s, hs⟩ := hf
  obtain ⟨t, ht⟩ := hg
  exact funext fun p => ndagger_nat hs ht x p

theorem proof_dagger_codiag {f : X → NSeg δ ((Y ⊕ X) ⊕ X)} (x : X) (hf : Adm f) :
    dagger (dagger f) x =
      dagger (fun x => bind (f x) (Sum.elim ret fun x' => ret (Sum.inr x'))) x := by
  refine Subtype.ext ?_
  have hinr : Adm fun x : X => (ret (Sum.inr x) : NSeg δ (Y ⊕ X)) := proof_adm_comp proof_adm_ret FsFun.inr
  have hk := proof_adm_elim (proof_adm_ret (δ := δ) (X := Y ⊕ X)) hinr
  have e : (fun x p => (bind (f x) (Sum.elim ret fun x' => ret (Sum.inr x'))).1 p) =
      nmerge fun x p => (f x).1 p := by
    have e₀ : (fun e p => (Sum.elim ret (fun x' => (ret (Sum.inr x') : NSeg δ (Y ⊕ X))) e).1 p) =
        Sum.elim nret fun x' p => nret (Sum.inr x') p := by
      funext e
      cases e <;> rfl
    funext x
    rw [proof_bind_val _ hk, e₀]
    rfl
  have e' : (fun x p => (dagger f x).1 p) = fun x p => ndagger δ (fun x p => (f x).1 p) x p := by
    funext x
    rw [proof_dagger_val hf]
  rw [proof_dagger_val (proof_adm_dagger hf), proof_dagger_val (proof_adm_bind' hf hk), e, e']
  obtain ⟨s, hs⟩ := hf
  exact funext fun p => ndagger_codiag hs (proof_kept_of f) x p

theorem proof_dagger_unif {f : X → NSeg δ (Y ⊕ X)} {g : Z → NSeg δ (Y ⊕ Z)} {t : Z → X} (hf : Adm f)
    (hg : Adm g) (ht : FsFun 𝔸 t)
    (h : ∀ z, f (t z) = bind (g z)
      (Sum.elim (fun y => ret (Sum.inl y)) fun z' => ret (Sum.inr (t z'))))
    (z : Z) : dagger f (t z) = dagger g z := by
  refine Subtype.ext ?_
  have hinl : Adm fun y : Y => (ret (Sum.inl y) : NSeg δ (Y ⊕ X)) := proof_adm_comp proof_adm_ret FsFun.inl
  have hinr : Adm fun z : Z => (ret (Sum.inr (t z)) : NSeg δ (Y ⊕ X)) :=
    proof_adm_comp (f := fun x : X => (ret (Sum.inr x) : NSeg δ (Y ⊕ X)))
      (proof_adm_comp (f := ret) (t := Sum.inr) proof_adm_ret FsFun.inr) ht
  have e₀ : (fun e p => (Sum.elim (fun y => (ret (Sum.inl y) : NSeg δ (Y ⊕ X)))
      (fun z' => ret (Sum.inr (t z'))) e).1 p) =
      Sum.elim (fun y p => nret (Sum.inl y) p) fun z' p => nret (Sum.inr (t z')) p := by
    funext e
    cases e <;> rfl
  have hk := proof_adm_elim hinl hinr
  rw [proof_dagger_val hf, proof_dagger_val hg]
  obtain ⟨s, hs⟩ := hf
  obtain ⟨s', hs'⟩ := hg
  obtain ⟨s'', hs''⟩ := ht
  refine funext fun p => ndagger_unif hs hs' hs'' (fun z p => ?_) z p
  have h1 := congrFun (congrArg Subtype.val (h z)) p
  rw [proof_bind_val _ hk, e₀] at h1
  exact h1

end NSeg

end SSA.Seg
