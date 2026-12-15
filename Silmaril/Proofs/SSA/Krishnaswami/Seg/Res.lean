module

public import Silmaril.SSA.Krishnaswami.Seg.Res.Defs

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

variable {M Fml hE hI hW} {X : Type u} [Nominal 𝔸 X]

section ThrF

variable (Fml)

omit [Infinite 𝔸] in
theorem proof_thrFs_adm {Y : Type u} [Nominal 𝔸 Y] {f : X → FsTree 𝔸 S Y} (hf : FsTree.Adm f) :
    FsTree.Adm fun x => thrFs Fml (f x) := by
  obtain ⟨s, hs⟩ := hf
  refine ⟨s, fun π hπ x => ?_⟩
  show π • (Tree.thrF (f x).1 : Tree (thrSigF 𝔸 Fml S).R Y) = Tree.thrF (f (π • x)).1
  rw [Tree.smul_thrF]
  exact congrArg Tree.thrF (hs π hπ x)

end ThrF

theorem proof_bisim_thrF_iff_segFam (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (c c' : FsTree 𝔸 S X) :
    M.Bisim (Tree.thrF c.1 : Tree (thrSigF 𝔸 Fml S).R X) (Tree.thrF c'.1) ↔
      ∀ (h : W) (E : Env 𝔸 W) [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸), E.Named G →
        ∀ q : E.FsQ, E.Fits h q.1 → M.segFam E G c (h, q) = M.segFam E G c' (h, q) := by
  rw [bisim_thrF_iff hE hI hW c.2 c'.2]
  obtain ⟨s, hs⟩ := c.2
  obtain ⟨s', hs'⟩ := c'.2
  constructor
  · intro H h E _ G hN q hfit
    have hcD : Supports (↑(s ∪ s' ∪ supp h) : Set 𝔸) c.1 := hs.mono (Finset.coe_subset.2
      (Finset.subset_union_left.trans Finset.subset_union_left))
    have hcD' : Supports (↑(s ∪ s' ∪ supp h) : Set 𝔸) c'.1 := hs'.mono (Finset.coe_subset.2
      (Finset.subset_union_right.trans Finset.subset_union_left))
    have hh : supp h ⊆ s ∪ s' ∪ supp h := Finset.subset_union_right
    exact (agreeNom_iff_segFam_of_supports.{u, u} hE hI hW hcD hcD' hh).1 (H _ h hcD hcD' hh)
      E G hN q hfit
  · intro H D h hcD hcD' hh
    exact (agreeNom_iff_segFam_of_supports.{u, u} hE hI hW hcD hcD' hh).2
      fun E _ G hN q hfit => H h E G hN q hfit

theorem proof_bisim_iff_segFam_cutCls (c c' : FsTree 𝔸 (thrSigF 𝔸 Fml S) X) :
    M.Bisim c.1 c'.1 ↔
      ∀ (h : W) (E : Env 𝔸 W) [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸), E.Named G →
        ∀ q : E.FsQ, E.Fits h q.1 →
          M.segFam E G (M.cutCls Fml hE hI hW c) (h, q) =
            M.segFam E G (M.cutCls Fml hE hI hW c') (h, q) := by
  obtain ⟨s, hs⟩ := c.2
  obtain ⟨s', hs'⟩ := c'.2
  have key : ∀ h : W, ∃ D : Finset 𝔸, Supports (↑D : Set 𝔸) c.1 ∧ Supports (↑D : Set 𝔸) c'.1 ∧
      supp h ⊆ D := fun h => ⟨s ∪ s' ∪ supp h,
    hs.mono (Finset.coe_subset.2 (Finset.subset_union_left.trans Finset.subset_union_left)),
    hs'.mono (Finset.coe_subset.2 (Finset.subset_union_right.trans Finset.subset_union_left)),
    Finset.subset_union_right⟩
  constructor
  · intro hb h E _ G hN q hfit
    obtain ⟨D, hcD, hcD', hh⟩ := key h
    have rel : M.RelNom (fun _ x x' _ => x = x') D
        (Tree.bind (Tree.cut c.1) fun e => Tree.ret (M.endCls Fml hE hI hW e))
        (Tree.bind (Tree.cut c'.1) fun e => Tree.ret (M.endCls Fml hE hI hW e)) h := by
      refine RelNom.bind hE hI hW (Tree.supports_cut hcD) (Tree.supports_cut hcD') hh
        (M.funSupports_endCls Fml hE hI hW _) (M.funSupports_endCls Fml hE hI hW _)
        (hb.unfold.seg D h hcD hcD' hh) ?_
      intro E _ D₂ q _ _ _ _ B N e h₁ q₁ B' e' _ _ hee
      exact RelNom.ret fun _ _ => Quotient.sound (Or.inr hee)
    have hsup := M.supports_cutCls Fml hE hI hW hcD
    have hsup' := M.supports_cutCls Fml hE hI hW hcD'
    exact (agreeNom_iff_segFam_of_supports.{u, u} hE hI hW hsup hsup' hh).1
      ((agreeNom_iff_relNom hE hI hW hsup hsup' hh).2 rel) E G hN q hfit
  · intro H
    refine (bisim_iff_exists hE hI hW).2 ⟨c.2, c'.2, fun h => ?_⟩
    obtain ⟨D, hcD, hcD', hh⟩ := key h
    refine ⟨D, ?_⟩
    have hsup := M.supports_cutCls Fml hE hI hW hcD
    have hsup' := M.supports_cutCls Fml hE hI hW hcD'
    have P := (agreeNom_iff_relNom hE hI hW hsup hsup' hh).1
      ((agreeNom_iff_segFam_of_supports.{u, u} hE hI hW hsup hsup' hh).2
        fun E _ G hN q hfit => H h E G hN q hfit)
    refine (RelNom.of_bind_ret hE hI hW (Tree.supports_cut hcD) (Tree.supports_cut hcD') hh
      (M.funSupports_endCls Fml hE hI hW _) (M.funSupports_endCls Fml hE hI hW _) P).mono_exits ?_
    rintro E _ D₂ q _ _ _ _ B N e h₁ q₁ B' e' ex _ ⟨_, hq⟩
    rcases Quotient.exact hq with rfl | hee
    · cases e with
      | inl x => exact Or.inl ⟨x, rfl, rfl⟩
      | inr t =>
        obtain ⟨k, v, κ, et⟩ := AExits.cut_end ex rfl c.2 t rfl
        exact Or.inr ⟨t, t, k, v, κ, κ, rfl, rfl, et, et, fun r =>
          Bisim.refl (Tree.fs_sub_of_fs et r)⟩
    · exact hee

end Machine

end SSA
