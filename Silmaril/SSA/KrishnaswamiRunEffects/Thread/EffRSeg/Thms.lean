module

public import Silmaril.SSA.KrishnaswamiRunEffects.Thread.EffRSeq.Thms
public import Silmaril.SSA.Krishnaswami9BA.Thread.UnitNb.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Thread.PoolLeRCut.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRunEffects.Thread.EffRSeg

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/EffRSeg.lean
   Revision 8534662a670c931932688fa01a0e2080c3c3ea1b. See docs/ssa/ssa-v2/krishnaswami-run-effects.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg Machine

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
  {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

theorem validRuns_of_safeD (hs : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D c p) :
    ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D c p :=
  proof_validRuns_of_safeD hs

theorem RoR.of_roSeg (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hnb : ∀ (a : S.Act) (w : W), M.step a w ≠ some ∅)
    (hp : supp p.1 ⊆ D) (hs : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D c p)
    (hro : M.RoSeg D c p.1) : RoR M sem D c p :=
  RoR.proof_of_roSeg hW hE hI hP hsem hnb hp hs hro

theorem RoR.of_piSafe (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hnb : ∀ (a : S.Act) (w : W), M.step a w ≠ some ∅)
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} (hp : supp p.1 ⊆ D)
    (hs : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D c p)
    (hπ : M.PiSafeRev sem M.psiRo (thrGen .ro) Q (fun _ => ∅) D c p) : RoR M sem D c p :=
  RoR.proof_of_piSafe hW hE hI hP hsem hnb hp hs hπ

theorem DetR.of_ends (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hnb : ∀ (a : S.Act) (w : W), M.step a w ≠ some ∅)
    (hp : supp p.1 ⊆ D) (hs : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D c p)
    (hΨ : M.psiDet (Tree.End 𝔸 Fml S X) D (Tree.cut c) p.1)
    (he : M.EndsIn (fun _ => Set.univ) D c p.1) : DetR M sem D c p :=
  DetR.proof_of_ends hW hE hI hP hsem hnb hp hs hΨ he

theorem DetR.of_piSafe (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hnb : ∀ (a : S.Act) (w : W), M.step a w ≠ some ∅)
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} (hp : supp p.1 ⊆ D)
    (hs : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D c p)
    (hπ : M.PiSafeRev sem M.psiDet (thrGen .det) Q (fun _ => ∅) D c p) : DetR M sem D c p :=
  DetR.of_ends hW hE hI hP hsem hnb hp hs hπ.unfold.seg
    (hπ.ends_exits fun _ _ _ hg => thrGen_det hg)

theorem NbR.of_piSafe
    (hnb : ∀ (a : S.Act) (w : W), M.step a w ≠ some ∅)
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    (hSpm : ∀ D₁ D₂ : Finset 𝔸, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂)
    (hs : M.SafeDRev sem (fun _ => Set.univ) Sp D c p)
    (hπ : M.PiSafeRev sem M.psiNb (thrGen .nb) Q Sp D c p) : NbR M sem Sp D c p :=
  NbR.proof_of_piSafe hnb hSpm hs hπ

end Pool

end SSA

-- Original SC spellings resolve to the same constants.

namespace SSA.SC.Pool.DetR
export _root_.SSA.Pool.DetR (of_ends of_piSafe)
end SSA.SC.Pool.DetR

namespace SSA.SC.Pool.NbR
export _root_.SSA.Pool.NbR (of_piSafe)
end SSA.SC.Pool.NbR

namespace SSA.SC.Pool.RoR
export _root_.SSA.Pool.RoR (of_piSafe of_roSeg)
end SSA.SC.Pool.RoR

namespace SSA.SC.Pool
export _root_.SSA.Pool (validRuns_of_safeD)
end SSA.SC.Pool
