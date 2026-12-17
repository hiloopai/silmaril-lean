module

public import Silmaril.SSA.KrishnaswamiRunEffects.Thread.EffRFrame.Thms
public import Silmaril.SSA.KrishnaswamiDetRuns.Thread.EffR.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDetRuns.Thread.EffRFrame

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

/-- Frame the part, intermediate post and loop invariant. -/
theorem DetR.frame (hW : NomSepAlg.W1 𝔸 W)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (h : DetR M sem D c p) (hj : Join p f pf) : DetR M sem D c pf :=
  DetR.proof_frame hW hsem h hj

/-- Frame any effect of a run-valid tree with empty stop post. -/
theorem UnitR.frame (hW : NomSepAlg.W1 𝔸 W)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {π : Pred}
    (hv : ValidRuns M sem Post (fun _ => ∅) D c p) (h : UnitR M sem π D c p)
    (hj : Join p f pf) : UnitR M sem π D c pf :=
  UnitR.proof_frame hW hsem hv h hj

end SSA.V4b3f8f5b.SC.Pool
