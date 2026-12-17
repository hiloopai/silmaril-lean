module

public import Silmaril.SSA.KrishnaswamiRunEffects.Thread.EffR.Thms
public import Silmaril.SSA.KrishnaswamiFrameRuns.Thread.PoolLeRFrameRuns.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolValidLoop.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRunEffects.Thread.EffRFrame

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/EffRFrame.lean
   Revision 8534662a670c931932688fa01a0e2080c3c3ea1b. See docs/ssa/ssa-v2/krishnaswami-run-effects.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
  {c : Tree (thrSigF 𝔸 Fml S).R X} {p f pf : Part 𝔸 W Fml}

theorem det_frame_one {c₀ : Tree S.R X} {h g hg : W} (hd : M.Det c₀ {h}) (hj : Join h g hg) :
    M.Det c₀ {hg} :=
  proof_det_frame_one hd hj

theorem RoR.frame (hW : NomSepAlg.W1 𝔸 W)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (h : RoR M sem D c p) (hj : Join p f pf) : RoR M sem D c pf :=
  RoR.proof_frame hW hsem h hj

theorem DetR.frame (hW : NomSepAlg.W1 𝔸 W)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (h : DetR M sem D c p) (hj : Join p f pf) : DetR M sem D c pf :=
  DetR.proof_frame hW hsem h hj

theorem NbR.frame (hW : NomSepAlg.W1 𝔸 W)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    (hv : ValidRuns M sem Post (fun _ => ∅) D c p) (h : NbR M sem (fun _ => ∅) D c p)
    (hj : Join p f pf) : NbR M sem (fun _ => ∅) D c pf :=
  NbR.proof_frame hW hsem hv h hj

theorem UnitR.frame (hW : NomSepAlg.W1 𝔸 W)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {π : Pred}
    (hv : ValidRuns M sem Post (fun _ => ∅) D c p) (h : UnitR M sem π D c p)
    (hj : Join p f pf) : UnitR M sem π D c pf :=
  UnitR.proof_frame hW hsem hv h hj

end Pool

end SSA

-- Original SC spellings resolve to the same constants.

namespace SSA.SC.Pool.DetR
export _root_.SSA.Pool.DetR (frame)
end SSA.SC.Pool.DetR

namespace SSA.SC.Pool.NbR
export _root_.SSA.Pool.NbR (frame)
end SSA.SC.Pool.NbR

namespace SSA.SC.Pool.RoR
export _root_.SSA.Pool.RoR (frame)
end SSA.SC.Pool.RoR

namespace SSA.SC.Pool.UnitR
export _root_.SSA.Pool.UnitR (frame)
end SSA.SC.Pool.UnitR

namespace SSA.SC.Pool
export _root_.SSA.Pool (det_frame_one)
end SSA.SC.Pool
