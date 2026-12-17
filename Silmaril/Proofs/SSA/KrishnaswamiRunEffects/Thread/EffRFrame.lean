module

public import Silmaril.SSA.KrishnaswamiRunEffects.Thread.EffR.Thms
public import Silmaril.SSA.KrishnaswamiFrameRuns.Thread.PoolLeRFrameRuns.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolValidLoop.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/EffRFrame.lean
   Revision 8534662a670c931932688fa01a0e2080c3c3ea1b. See docs/ssa/ssa-v2/krishnaswami-run-effects.md. -/

public section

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

theorem proof_det_frame_one {c₀ : Tree S.R X} {h g hg : W} (hd : M.Det c₀ {h}) (hj : Join h g hg) :
    M.Det c₀ {hg} := by
  rintro _ rfl g' w hw
  obtain ⟨fg, -, hfg⟩ := SepAlg.join_assoc hj hw
  exact hd h rfl fg w hfg

theorem RoR.proof_frame (hW : NomSepAlg.W1 𝔸 W)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (h : RoR M sem D c p) (hj : Join p f pf) : RoR M sem D c pf :=
  h.imp (fun ⟨e, he⟩ => ⟨e, SSA.SC.Pool.LeRet.frame_runs hW hsem he hj⟩)
    fun h0 => SSA.SC.Pool.LeRet.frame_runs hW hsem h0 hj

theorem DetR.proof_frame (hW : NomSepAlg.W1 𝔸 W)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (h : DetR M sem D c p) (hj : Join p f pf) : DetR M sem D c pf := by
  obtain ⟨s, c₀, hc₀, hd, hle⟩ := h
  exact ⟨s, c₀, hc₀, proof_det_frame_one hd hj.1, SSA.SC.Pool.LeRet.frame_runs hW hsem hle hj⟩

theorem NbR.proof_frame (hW : NomSepAlg.W1 𝔸 W)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    (hv : ValidRuns M sem Post (fun _ => ∅) D c p) (h : NbR M sem (fun _ => ∅) D c p)
    (hj : Join p f pf) : NbR M sem (fun _ => ∅) D c pf :=
  SSA.SC.Pool.ShowsStuckS.frame_runs hW hsem hv
    (ValidRuns.bot (fun _ => (Set.univ : Set (X × Part 𝔸 W Fml))) (fun _ => ∅) D p) h hj

theorem UnitR.proof_frame (hW : NomSepAlg.W1 𝔸 W)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {π : Pred}
    (hv : ValidRuns M sem Post (fun _ => ∅) D c p) (h : UnitR M sem π D c p)
    (hj : Join p f pf) : UnitR M sem π D c pf := by
  cases π with
  | ro => exact RoR.proof_frame hW hsem h hj
  | det => exact DetR.proof_frame hW hsem h hj
  | nb => exact NbR.proof_frame hW hsem hv h hj

end Pool

end SSA
