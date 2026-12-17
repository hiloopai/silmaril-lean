module

public import Silmaril.SSA.KrishnaswamiRunEffects.Thread.EffRSeg.Thms
public import Silmaril.SSA.KrishnaswamiDetRuns.Thread.EffR.Thms

/- Neel Krishnaswami, ssa-v2, lean/SSA/SC/Thread/EffRSeg.lean
   Revision 4b3f8f5b7262073b5b7288ca9a6c4dc4423496b1.
   See NOTICES/KrishnaswamiSSA and docs/ssa/ssa-v2/krishnaswami-det-runs-thread.md. -/

public section

universe u

namespace SSA.V4b3f8f5b.SC.Pool

open Nom SepAlg Machine
open _root_.SSA.Pool hiding DetR UnitR
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
  {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

theorem DetR.proof_of_ends (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hnb : ∀ (a : S.Act) (w : W), M.step a w ≠ some ∅)
    (hp : supp p.1 ⊆ D) (hs : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D c p)
    (hΨ : M.psiDet (Tree.End 𝔸 Fml S X) D (Tree.cut c) p.1)
    (he : M.EndsIn (fun _ => Set.univ) D c p.1) : DetR M sem D c p := by
  have hc := hs.supports
  have hcc := Tree.supports_cut (𝔸 := 𝔸) hc
  have hun : FunSupports (↑D : Set 𝔸) (Tree.unEnd : Tree.End 𝔸 Fml S X → Tree S.R X) :=
    Tree.funSupports_unEnd _
  have hc₀ : Supports (↑D : Set 𝔸) (Tree.exits c) := Tree.supports_exits hc
  refine .thr (D₁ := D) (Tree.exits c) subset_rfl hc₀ ?_ ?_
  · -- `Ψ_det` of the first segment with its exits as results
    refine Machine.psiDet_bind hE hI hW hP hcc hun hΨ fun D' z h' hx => ?_
    obtain ⟨x, rfl, -⟩ := he D' z h' hx
    exact Machine.psiDet_ret D' x h'
  · refine (EquivR.of_cut hW hE hI hsem hnb (validRuns_of_safeD hs)
      (validRuns_of_safeD (safeD_thrF_exits hs he)) ?_).1
    -- the two first segments agree along frames
    rw [Tree.cut_thrF, Tree.exits, Tree.bind_assoc]
    have h1 : M.AgreeNom D (Tree.bind (Tree.cut c) Tree.ret)
        (Tree.bind (Tree.cut c) fun e =>
          Tree.bind (Tree.unEnd e) fun x => Tree.ret (Sum.inl x)) p.1 := by
      refine Machine.AgreeNom.bind hE hI hW hcc hcc hp (fun π _ e => Tree.smul_ret π e)
        (fun π hπ e => ?_) (Machine.AgreeNom.refl _ _ _) fun e h' hx => ?_
      · rw [Tree.smul_bind, hun π hπ]
        congr 1
        funext x
        rw [Tree.smul_ret, Sum.smul_inl, smul_inv_smul]
      · obtain ⟨E, _, D₁, q, B, N, q', hD₁, hN, hq, hfit, hex⟩ := hx
        obtain ⟨D', h₁, hend, -, -⟩ := Machine.AExits.segEnd hI hW hP hex
          ⟨hN, hcc.mono (Finset.coe_subset.2 hD₁), hp.trans hD₁, hq⟩ hD₁ hcc
          (Machine.psiDet_safe hΨ) (join_emp p.1)
        obtain ⟨x, rfl, -⟩ := he D' e h₁ hend
        simp only [Tree.unEnd, Sum.elim_inl, Tree.ret_bind]
        exact Machine.AgreeNom.refl _ _ _
    rwa [Tree.bind_ret] at h1

end SSA.V4b3f8f5b.SC.Pool
