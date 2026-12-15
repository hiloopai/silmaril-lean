module

public import Silmaril.SSA.Krishnaswami.Seg.Trees.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/Trees.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe a u

namespace SSA

open Nom OmegaCompletePartialOrder Dom

namespace Tree

variable {Act : Type u} {R : Act → Type u} {X Y Z : Type u}

theorem proof_dagger_unif (f : X → Tree R (Y ⊕ X)) (g : Z → Tree R (Y ⊕ Z)) (t : Z → X)
    (h : ∀ z, f (t z) =
      bind (g z) (Sum.elim (fun y => ret (Sum.inl y)) fun z' => ret (Sum.inr (t z'))))
    (z : Z) : dagger f (t z) = dagger g z := by
  have hu : ωScottContinuous (fun (φ : X → Tree R Y) (z : Z) => φ (t z)) :=
    ωScottContinuous.of_apply₂ fun z => ωScottContinuous.apply (t z)
  have hcomm : ∀ φ : X → Tree R Y, (fun z => dagF f φ (t z)) = dagF g fun z => φ (t z) := by
    intro φ
    funext z
    show bind (f (t z)) (Sum.elim ret φ) = bind (g z) (Sum.elim ret fun z => φ (t z))
    rw [h z, bind_assoc]
    congr 1
    funext e
    cases e with
    | inl y => exact ret_bind _ _
    | inr z' => exact ret_bind _ _
  exact congrFun (lfp_fusion (dagF_cont f) (dagF_cont g) hu rfl hcomm) z

end Tree

namespace FsTree

variable {𝔸 : Type a} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
  [∀ k, MulAction (FinPerm 𝔸) (S.Arg k)] [∀ k, MulAction (FinPerm 𝔸) (S.Ret k)]
  {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

omit [Infinite 𝔸] in
theorem proof_bind_val (t : FsTree 𝔸 S X) {f : X → FsTree 𝔸 S Y} (hf : Adm f) :
    (bind t f).1 = Tree.bind t.1 fun x => (f x).1 := by
  obtain ⟨s, hs⟩ := t.2
  obtain ⟨s', hf⟩ := hf
  refine Tree.fs_val (s := s ∪ s') ?_
  rw [Finset.coe_union]
  exact Tree.supports_bind hs hf

theorem proof_dagger_val {f : X → FsTree 𝔸 S (Y ⊕ X)} (hf : Adm f) (x : X) :
    (dagger f x).1 = Tree.dagger (fun x => (f x).1) x := by
  obtain ⟨s, hf⟩ := hf
  refine Tree.fs_val (s := s ∪ supp x) fun π hπ => ?_
  rw [hf.dagger π (fun a ha => hπ a (by simp [Finset.mem_coe.1 ha])) x,
    smul_eq_of_fixes_supp fun a ha => hπ a (by simp [ha])]

theorem proof_adm_ret : Adm (ret : X → FsTree 𝔸 S X) :=
  ⟨∅, fun π _ x => Tree.smul_ret π x⟩

omit [Infinite 𝔸] in
theorem proof_adm_comp {f : Y → FsTree 𝔸 S Z} {t : X → Y} (hf : Adm f) (ht : FsFun 𝔸 t) :
    Adm fun x => f (t x) := by
  obtain ⟨s, hs⟩ := hf
  obtain ⟨s', ht⟩ := ht
  refine ⟨s ∪ s', fun π hπ x => ?_⟩
  have h1 : π • (f (t x)).1 = (f (π • t x)).1 :=
    hs π (fun a ha => hπ a (by simp [Finset.mem_coe.1 ha])) (t x)
  rw [h1, ht π (fun a ha => hπ a (by simp [ha])) x]

omit [Infinite 𝔸] in
theorem proof_adm_elim {f : X → FsTree 𝔸 S Z} {g : Y → FsTree 𝔸 S Z} (hf : Adm f) (hg : Adm g) :
    Adm (Sum.elim f g) := by
  obtain ⟨s, hs⟩ := hf
  obtain ⟨s', hs'⟩ := hg
  refine ⟨s ∪ s', fun π hπ e => ?_⟩
  cases e with
  | inl x => exact hs π (fun a ha => hπ a (by simp [Finset.mem_coe.1 ha])) x
  | inr y => exact hs' π (fun a ha => hπ a (by simp [Finset.mem_coe.1 ha])) y

theorem proof_adm_bind {f : X → FsTree 𝔸 S Y} {g : X → Y → FsTree 𝔸 S Z} (hf : Adm f)
    (hg : Adm fun p : X × Y => g p.1 p.2) : Adm fun x => bind (f x) (g x) := by
  obtain ⟨s, hs⟩ := hf
  obtain ⟨s', hs'⟩ := hg
  have hgx : ∀ x, Adm (g x) := fun x => ⟨s' ∪ supp x, fun π hπ y => by
    have h1 : π • (g x y).1 = (g (π • x) (π • y)).1 :=
      hs' π (fun a ha => hπ a (by simp [Finset.mem_coe.1 ha])) (x, y)
    have hx : π • x = x := smul_eq_of_fixes_supp fun a ha => hπ a (by simp [ha])
    rw [hx] at h1
    exact h1⟩
  refine ⟨s ∪ s', fun π hπ x => ?_⟩
  show π • (bind (f x) (g x)).1 = (bind (f (π • x)) (g (π • x))).1
  have h1 : π • (f x).1 = (f (π • x)).1 :=
    hs π (fun a ha => hπ a (by simp [Finset.mem_coe.1 ha])) x
  rw [proof_bind_val _ (hgx x), proof_bind_val _ (hgx (π • x)), Tree.smul_bind, h1]
  congr 1
  funext y
  have h2 : π • (g x (π⁻¹ • y)).1 = (g (π • x) (π • π⁻¹ • y)).1 :=
    hs' π (fun a ha => hπ a (by simp [Finset.mem_coe.1 ha])) (x, π⁻¹ • y)
  rw [h2, smul_inv_smul]

theorem proof_adm_bind' {f : X → FsTree 𝔸 S Y} {g : Y → FsTree 𝔸 S Z} (hf : Adm f) (hg : Adm g) :
    Adm fun x => bind (f x) g :=
  proof_adm_bind (g := fun _ => g) hf (proof_adm_comp hg FsFun.snd)

theorem proof_adm_dagger {f : X → FsTree 𝔸 S (Y ⊕ X)} (hf : Adm f) : Adm (dagger f) := by
  have e : (fun x => (dagger f x).1) = Tree.dagger fun x => (f x).1 :=
    funext fun x => proof_dagger_val hf x
  obtain ⟨s, hs⟩ := hf
  exact ⟨s, by rw [e]; exact hs.dagger⟩

theorem proof_bind_assoc (m : FsTree 𝔸 S X) {f : X → FsTree 𝔸 S Y} {g : Y → FsTree 𝔸 S Z}
    (hf : Adm f) (hg : Adm g) : bind (bind m f) g = bind m fun x => bind (f x) g := by
  refine Subtype.ext ?_
  have hfg : Adm fun x => bind (f x) g := proof_adm_bind' hf hg
  rw [proof_bind_val (bind m f) hg, proof_bind_val m hf, proof_bind_val m hfg, Tree.bind_assoc]
  congr 1
  funext x
  exact (proof_bind_val (f x) hg).symm

theorem proof_dagger_fix {f : X → FsTree 𝔸 S (Y ⊕ X)} (x : X) (hf : Adm f) :
    dagger f x = bind (f x) (Sum.elim ret (dagger f)) := by
  refine Subtype.ext ?_
  rw [proof_dagger_val hf, proof_bind_val (f x) (proof_adm_elim proof_adm_ret (proof_adm_dagger hf)), Tree.dagger_fix]
  congr 1
  funext e
  cases e with
  | inl y => rfl
  | inr x' => exact (proof_dagger_val hf x').symm

theorem proof_dagger_nat {f : X → FsTree 𝔸 S (Y ⊕ X)} {g : Y → FsTree 𝔸 S Z} (x : X) (hf : Adm f)
    (hg : Adm g) :
    bind (dagger f x) g =
      dagger (fun x => bind (f x)
        (Sum.elim (fun y => bind (g y) fun z => ret (Sum.inl z)) fun x' => ret (Sum.inr x'))) x := by
  refine Subtype.ext ?_
  have hinl : Adm fun z : Z => (ret (Sum.inl z) : FsTree 𝔸 S (Z ⊕ X)) := proof_adm_comp proof_adm_ret FsFun.inl
  have hinr : Adm fun x' : X => (ret (Sum.inr x') : FsTree 𝔸 S (Z ⊕ X)) := proof_adm_comp proof_adm_ret FsFun.inr
  have hK := proof_adm_elim (proof_adm_bind' hg hinl) hinr
  have hbody := proof_adm_bind' hf hK
  rw [proof_bind_val _ hg, proof_dagger_val hf, proof_dagger_val hbody, Tree.dagger_bind]
  congr 1
  funext x
  rw [proof_bind_val (f x) hK]
  congr 1
  funext e
  cases e with
  | inl y => exact (proof_bind_val (g y) hinl).symm
  | inr x' => rfl

theorem proof_dagger_codiag {f : X → FsTree 𝔸 S ((Y ⊕ X) ⊕ X)} (x : X) (hf : Adm f) :
    dagger (dagger f) x =
      dagger (fun x => bind (f x) (Sum.elim ret fun x' => ret (Sum.inr x'))) x := by
  refine Subtype.ext ?_
  have hK : Adm (Sum.elim ret fun x' : X => (ret (Sum.inr x') : FsTree 𝔸 S (Y ⊕ X))) :=
    proof_adm_elim proof_adm_ret (proof_adm_comp proof_adm_ret FsFun.inr)
  have hbody := proof_adm_bind' hf hK
  have e : (fun x => (dagger f x).1) = Tree.dagger fun x => (f x).1 :=
    funext fun x => proof_dagger_val hf x
  rw [proof_dagger_val (proof_adm_dagger hf), e, proof_dagger_val hbody, Tree.dagger_codiag]
  congr 1
  funext x
  rw [proof_bind_val (f x) hK]
  congr 1
  funext e
  rcases e with _ | _ <;> rfl

theorem proof_dagger_unif {f : X → FsTree 𝔸 S (Y ⊕ X)} {g : Z → FsTree 𝔸 S (Y ⊕ Z)} {t : Z → X}
    (hf : Adm f) (hg : Adm g) (ht : FsFun 𝔸 t)
    (h : ∀ z, f (t z) =
      bind (g z) (Sum.elim (fun y => ret (Sum.inl y)) fun z' => ret (Sum.inr (t z'))))
    (z : Z) : dagger f (t z) = dagger g z := by
  refine Subtype.ext ?_
  have hK : Adm (Sum.elim (fun y => (ret (Sum.inl y) : FsTree 𝔸 S (Y ⊕ X)))
      fun z' => ret (Sum.inr (t z'))) :=
    proof_adm_elim (proof_adm_comp proof_adm_ret FsFun.inl) (proof_adm_comp proof_adm_ret (FsFun.inr.comp ht))
  rw [proof_dagger_val hf, proof_dagger_val hg]
  refine Tree.proof_dagger_unif _ _ t (fun z => ?_) z
  have h' := congrArg Subtype.val (h z)
  rw [proof_bind_val (g z) hK] at h'
  rw [h']
  congr 1
  funext e
  rcases e with _ | _ <;> rfl

end FsTree

end SSA
