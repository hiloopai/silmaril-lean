module

public import Silmaril.SSA.KrishnaswamiRunEffects.Thread.EffRSeg.Thms
public import Silmaril.SSA.KrishnaswamiDetRuns.Thread.EffR.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDetRuns.Thread.EffRSeg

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

/-- The exits of a safe deterministic first segment give a deterministic bound. -/
theorem DetR.of_ends (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hnb : ∀ (a : S.Act) (w : W), M.step a w ≠ some ∅)
    (hp : supp p.1 ⊆ D) (hs : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D c p)
    (hΨ : M.psiDet (Tree.End 𝔸 Fml S X) D (Tree.cut c) p.1)
    (he : M.EndsIn (fun _ => Set.univ) D c p.1) : DetR M sem D c p :=
  DetR.proof_of_ends hW hE hI hP hsem hnb hp hs hΨ he

/-- Transfer the segment determinacy promise to the run order. -/
theorem DetR.of_piSafe (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hnb : ∀ (a : S.Act) (w : W), M.step a w ≠ some ∅)
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} (hp : supp p.1 ⊆ D)
    (hs : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D c p)
    (hπ : M.PiSafeRev sem M.psiDet (thrGen .det) Q (fun _ => ∅) D c p) : DetR M sem D c p :=
  DetR.of_ends hW hE hI hP hsem hnb hp hs hπ.unfold.seg
    (hπ.ends_exits fun _ _ _ hg => thrGen_det hg)

end SSA.V4b3f8f5b.SC.Pool
