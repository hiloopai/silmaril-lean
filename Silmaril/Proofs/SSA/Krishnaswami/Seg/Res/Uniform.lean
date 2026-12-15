module

public import Silmaril.SSA.Krishnaswami.Thread.BisimIter.Thms
public import Silmaril.SSA.Krishnaswami.Seg.Quot.Thms
public import Silmaril.SSA.Krishnaswami.Seg.Trees.Thms
public import Silmaril.SSA.Krishnaswami.Seg.SegAgree.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/Res.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u w

namespace SSA

open Nom SepAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]

namespace Machine

variable (M : Machine 𝔸 S W) (Fml : Type u) [Nominal 𝔸 Fml] (hE : M.Equivariant)
  (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)

include hE hI hW

theorem proof_res_bind {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]
    {m m' : FsTree 𝔸 (thrSigF 𝔸 Fml S) X} {f g : X → FsTree 𝔸 (thrSigF 𝔸 Fml S) Y}
    (hf : FsTree.Adm f) (hg : FsTree.Adm g) (hm : M.Bisim m.1 m'.1)
    (hfg : ∀ x, M.Bisim (f x).1 (g x).1) :
    M.Bisim (FsTree.bind m f).1 (FsTree.bind m' g).1 := by
  have hf' : FsTree.Adm f := hf
  have hg' : FsTree.Adm g := hg
  obtain ⟨s, hs⟩ := hf'
  obtain ⟨s', hs'⟩ := hg'
  rw [FsTree.bind_val m hf, FsTree.bind_val m' hg]
  exact Bisim.bind hE hI hW (hs.mono (Finset.coe_subset.2 Finset.subset_union_left))
    (hs'.mono (Finset.coe_subset.2 (Finset.subset_union_right (s₁ := s)))) hm hfg

theorem proof_res_dagger {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]
    {f g : X → FsTree 𝔸 (thrSigF 𝔸 Fml S) (Y ⊕ X)}
    (hf : FsTree.Adm f) (hg : FsTree.Adm g) (h : ∀ x, M.Bisim (f x).1 (g x).1) (x : X) :
    M.Bisim (FsTree.dagger f x).1 (FsTree.dagger g x).1 := by
  have hf' : FsTree.Adm f := hf
  have hg' : FsTree.Adm g := hg
  obtain ⟨s, hs⟩ := hf'
  obtain ⟨s', hs'⟩ := hg'
  rw [FsTree.dagger_val hf, FsTree.dagger_val hg]
  exact Bisim.dagger hE hI hW (hs.mono (Finset.coe_subset.2 Finset.subset_union_left))
    (hs'.mono (Finset.coe_subset.2 (Finset.subset_union_right (s₁ := s)))) h x

theorem proof_res_unif {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
    {f : X → FsTree 𝔸 (thrSigF 𝔸 Fml S) (Y ⊕ X)}
    {g : Z → FsTree 𝔸 (thrSigF 𝔸 Fml S) (Y ⊕ Z)} {t : Z → X}
    (hf : FsTree.Adm f) (hg : FsTree.Adm g) (ht : FsFun 𝔸 t)
    (h : ∀ z, M.Bisim (f (t z)).1 (FsTree.bind (g z) (Sum.elim
      (fun y => FsTree.ret (Sum.inl y)) (fun z' => FsTree.ret (Sum.inr (t z'))))).1) (z : Z) :
    M.Bisim (FsTree.dagger f (t z)).1 (FsTree.dagger g z).1 := by
  have hf' : FsTree.Adm f := hf
  have hg' : FsTree.Adm g := hg
  have hK : FsTree.Adm (Sum.elim
      (fun y => (FsTree.ret (Sum.inl y) : FsTree 𝔸 (thrSigF 𝔸 Fml S) (Y ⊕ X)))
      fun z' => FsTree.ret (Sum.inr (t z'))) :=
    FsTree.adm_elim (FsTree.adm_comp FsTree.adm_ret FsFun.inl)
      (FsTree.adm_comp FsTree.adm_ret (FsFun.inr.comp ht))
  obtain ⟨s, hs⟩ := hf'
  obtain ⟨s', hs'⟩ := hg'
  obtain ⟨s'', hs''⟩ := ht
  rw [FsTree.dagger_val hf, FsTree.dagger_val hg]
  refine Bisim.unif (s₀ := s ∪ s' ∪ s'') hE hI hW
    (hs.mono (Finset.coe_subset.2 (Finset.subset_union_left.trans Finset.subset_union_left)))
    (hs'.mono (Finset.coe_subset.2 (Finset.subset_union_right.trans Finset.subset_union_left)))
    (fun π hπ x => hs'' π (fun a ha => hπ a (Finset.mem_coe.2 (Finset.mem_union_right _ ha))) x)
    (fun z => ?_) z
  have h' : M.Bisim (f (t z)).1 (FsTree.bind (g z) (Sum.elim
      (fun y => (FsTree.ret (Sum.inl y) : FsTree 𝔸 (thrSigF 𝔸 Fml S) (Y ⊕ X)))
      fun z' => FsTree.ret (Sum.inr (t z')))).1 := h z
  rw [FsTree.bind_val (g z) hK] at h'
  have e : (fun x => (Sum.elim
      (fun y => (FsTree.ret (Sum.inl y) : FsTree 𝔸 (thrSigF 𝔸 Fml S) (Y ⊕ X)))
      (fun z' => FsTree.ret (Sum.inr (t z'))) x).1) =
      Sum.elim (fun y => Tree.ret (Sum.inl y)) fun z' => Tree.ret (Sum.inr (t z')) := by
    funext w
    rcases w with _ | _ <;> rfl
  rw [e] at h'
  exact h'

theorem proof_end_equivalence (X : Type u) [Nominal 𝔸 X] :
    Equivalence (fun e e' : Tree.End 𝔸 Fml S X => e = e' ∨ EndBisim M.Bisim e e') :=
  ⟨fun _ => Or.inl rfl,
    fun h => h.elim (fun h => Or.inl h.symm) fun h =>
      Or.inr ((EndBisim.symm h).mono fun _ _ hr => hr.symm),
    fun h h' => by
      rcases h with rfl | h
      · exact h'
      · rcases h' with rfl | h'
        · exact Or.inr h
        · exact Or.inr ((h.comp h').mono fun _ _ ⟨_, h1, h2⟩ => h1.trans hE hI hW h2)⟩

end Machine

end SSA
