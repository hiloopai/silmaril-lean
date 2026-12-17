module

public import Silmaril.SSA.KrishnaswamiUnifForward.Thread.PoolSidesPE.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolSidesPEKnown.lean
   Revision eacde6ef2bf24484bb990e54ee63f9546111c73c. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.Veacde6ef.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.Vc314fd3e.SC.Pool
open _root_.SSA.V710257e1.SC.Pool (SafeActs)
open _root_.SSA.SC.Pool.Script (Mv)
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

/-- **(PE) with `u` known and the tree known.**  `PEOk` with the hypotheses `u ∈ D` and
`Supports D c`. -/
def PEOkKn (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (own : W → Finset 𝔸) : Prop :=
  PEHyp M sem own →
  ∀ (G : Finset 𝔸) (H : Set (SHist 𝔸 W Fml X)) (u u' : 𝔸) (D : Finset 𝔸) (T : Tbl 𝔸 W Fml)
    (t : 𝔸) (c : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) (o : Option Fml)
    (h : SHist 𝔸 W Fml X) (D₁ : Finset 𝔸) (σ₁ : Cfg 𝔸 S W Fml X) (h₁ : SHist 𝔸 W Fml X)
    (PL PT : Finset 𝔸),
    Script.Ok G H → Start (Env.script G H) D T t p o h →
    u ∈ D → Supports (↑D : Set 𝔸) c →
    Fits sem (Cfg.one T t c p o) h.part → u' ∉ D₁ →
    FinPerm.swap u u' • p = p → FinPerm.swap u u' t = t → FinPerm.swap u u' • o = o →
    (∀ v, (sdCut M sem (Env.script G H) (FinPerm.swap u u')).Reach
        ((D, Cfg.one T t c p o, h), ∅, ∅) v → SafeActs M v.1.2.1) →
    (sdCut M sem (Env.script G H) (FinPerm.swap u u')).Reach
      ((D, Cfg.one T t c p o, h), ∅, ∅) ((D₁, σ₁, h₁), PL, PT) →
    ∃ (D₁' : Finset 𝔸) (σ₁' : Cfg 𝔸 S W Fml X),
      (sys M sem (Env.script (G.map (FinPerm.swap u u').toEmbedding)
          (FinPerm.swap u u' • H))).Reach
        (D ∪ {u'}, Cfg.one (FinPerm.swap u u' • T) t c p o, FinPerm.swap u u' • h)
        (D₁', σ₁', FinPerm.swap u u' • h₁) ∧
      SdMix (FinPerm.swap u u') PL PT σ₁ σ₁' ∧
      ∀ (l : MvLbl 𝔸 W Fml X) (σ₂ : Cfg 𝔸 S W Fml X) (g₂ : Part 𝔸 W Fml),
        Move sem σ₁ h₁.part l σ₂ g₂ → Fits sem σ₂ g₂ → TakesPool PL PT l →
        ∃ (σ₂' : Cfg 𝔸 S W Fml X) (g₂' : Part 𝔸 W Fml),
          Move sem σ₁' (FinPerm.swap u u' • h₁).part l σ₂' g₂' ∧ Fits sem σ₂' g₂'

end SSA.Veacde6ef.SC.Pool
