module

public import Silmaril.SSA.KrishnaswamiRunEffects.Thread.EffRFrame.Thms
public import Silmaril.SSA.KrishnaswamiDetRuns.Thread.EffR.Thms

/- Neel Krishnaswami, ssa-v2, lean/SSA/SC/Thread/EffRFrame.lean
   Revision 4b3f8f5b7262073b5b7288ca9a6c4dc4423496b1.
   See NOTICES/KrishnaswamiSSA and docs/ssa/ssa-v2/krishnaswami-det-runs-thread.md. -/

public section

universe u

namespace SSA.V4b3f8f5b.SC.Pool

open Nom SepAlg
open _root_.SSA.Pool hiding DetR UnitR
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
  {c : Tree (thrSigF 𝔸 Fml S).R X} {p f pf : Part 𝔸 W Fml}

theorem DetR.proof_frame (hW : NomSepAlg.W1 𝔸 W)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (h : DetR M sem D c p) (hj : Join p f pf) : DetR M sem D c pf := by
  have hW' := part_W1 (Fml := Fml) hW
  induction h generalizing f pf with
  | thr c₀ hD hc₀ hd hle =>
    exact .thr c₀ hD hc₀ (det_frame_one hd hj.1) (SSA.Pool.Frame8126df13.LeRet.frame_runs hW hsem hle hj)
  | seq u κ Mid hD hκ hsd hv _ _ hle ihu ihk =>
    refine .seq u κ (Machine.framePostD Mid f) hD hκ hsd (ValidRuns.frame hW hsem hv hj) (ihu hj)
      (fun D' z r' hDD hz hr hm => ?_) (SSA.Pool.Frame8126df13.LeRet.frame_runs hW hsem hle hj)
    obtain ⟨D'', hD'', r, hjr, hmr⟩ := hm
    refine ihk D' z r hDD hz (fun a ha => hr ?_) ⟨D'', hD'', hmr⟩ hjr
    rw [hW' _ _ _ hjr]
    exact Finset.mem_union_left _ ha
  | loop b J a hD hJ hb hsd hv _ ha hm hle ih =>
    refine .loop b (Machine.framePostD J f) a hD
      (fun D₂ D₃ h23 y ⟨r, hjr, hmr⟩ => ⟨r, hjr, hJ D₂ D₃ h23 hmr⟩) hb hsd
      (fun D' a' r' hs ha' ⟨r, hjr, hmr⟩ => ?_)
      (fun D' a' r' hs ha' ⟨r, hjr, hmr⟩ => ih D' a' r hs ha' hmr hjr) ha ⟨_, hj, hm⟩
      (SSA.Pool.Frame8126df13.LeRet.frame_runs hW hsem hle hj)
    refine ValidRuns.conseq (ValidRuns.frame hW hsem (hv D' a' r hs ha' hmr) hjr)
      (fun D'' y ⟨r₁, hj₁, hm₁⟩ => ?_) fun _ => subset_rfl
    obtain ⟨z, r₂⟩ := y
    cases z with
    | inl x => exact trivial
    | inr a'' => exact ⟨r₁, hj₁, hm₁⟩

theorem UnitR.proof_frame (hW : NomSepAlg.W1 𝔸 W)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {π : Pred}
    (hv : ValidRuns M sem Post (fun _ => ∅) D c p) (h : UnitR M sem π D c p)
    (hj : Join p f pf) : UnitR M sem π D c pf := by
  cases π with
  | ro => exact RoR.frame hW hsem h hj
  | det => exact DetR.proof_frame hW hsem h hj
  | nb => exact NbR.frame hW hsem hv h hj

end SSA.V4b3f8f5b.SC.Pool
