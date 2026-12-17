module

public import Silmaril.SSA.RunCong.Choice.Defs
public import Silmaril.SSA.RunCong.Choice.Bridge.Thms
public import Silmaril.SSA.RunCong.Choice.Flip.Thms
public import Silmaril.SSA.RunCong.Choice.Scheduler.Thms
import Silmaril.Proofs.SSA.RunCong.Choice.Regions

/-!
Choice, run refinement, and the region bridge of SC/Conc/LePoolR.

Neel Krishnaswami, *ssa-v2*, notes/concurrent/refinement.md §4.15, row 8,
at 212a869c4e9041f8e76f2ae708ad5dfabe25f039. Silmaril extension, 17 December 2026.
-/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg 𝔸 W] {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
  {r r' u v : CTm T Γ ξ l .reg} {P : CAssn T Γ}

/-- A choice satisfies the run triple at the original label post exactly when both branches do. -/
theorem cValidReg_choice_runs_iff :
    (scRuns T).ValidReg L (CTm.choice r r') P ↔
      (scRuns T).ValidReg L r P ∧ (scRuns T).ValidReg L r' P :=
  RunChoice.cValidReg_choice_runs_iff

/-- The observational order between run-valid regions includes both validity clauses of `LeRet`. -/
theorem _root_.SSA.Designated.SC.PoolLeAtR.leR_runs
    (hv : (scRuns T).ValidReg L r P) (hv' : (scRuns T).ValidReg L r' P) (h : PoolLeAtR r r' P)
    (γ : I.env Γ) (q : LPart 𝔸 W T.Fml) (hq : q ∈ P.sat γ) (D : Finset 𝔸)
    (hg : supp γ ⊆ D) (hp : supp q.1 ⊆ D) :
    Pool.LeRet I.Mt T.sem D (r.den γ) (r'.den γ) q.1 :=
  RunChoice.leR_runs hv hv' h γ q hq D hg hp

/-- Only the left branch has to be valid for this directional inclusion. -/
theorem poolLeAt_choice_left_runs
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    (hv : (scRuns T).ValidReg L r P) (r' : CTm T Γ ξ l .reg) :
    PoolLeAtR r (CTm.choice r r') P :=
  RunChoice.poolLeAt_choice_left_runs hE hI hW1 hnb hv r'

/-- Only the right branch has to be valid for this directional inclusion. -/
theorem poolLeAt_choice_right_runs
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    (r : CTm T Γ ξ l .reg) (hv' : (scRuns T).ValidReg L r' P) :
    PoolLeAtR r' (CTm.choice r r') P :=
  RunChoice.poolLeAt_choice_right_runs hE hI hW1 hnb r hv'

/-- Discarding an unused choice preserves all five observations. -/
theorem poolEqAt_choice_self_runs
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    (hv : (scRuns T).ValidReg L r P) : PoolEqAtR (CTm.choice r r) r P :=
  RunChoice.poolEqAt_choice_self_runs hE hI hW1 hnb hv

/-- Choice preserves both directional comparisons. Nonblocking is unnecessary here. -/
theorem _root_.SSA.Designated.SC.PoolLeAtR.choice_mono_runs
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hv : (scRuns T).ValidReg L r P) (hv' : (scRuns T).ValidReg L r' P)
    (hu : (scRuns T).ValidReg L u P) (hw : (scRuns T).ValidReg L v P)
    (h₁ : PoolLeAtR r u P) (h₂ : PoolLeAtR r' v P) :
    PoolLeAtR (CTm.choice r r') (CTm.choice u v) P :=
  RunChoice.choice_mono_runs hE hI hW1 hL hv hv' hu hw h₁ h₂

/-- Choice is a least upper bound for the observational order on valid regions. -/
theorem poolLeAt_choice_runs_iff
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    (hL : ∀ a, I.mach.LocalAct a)
    (hv : (scRuns T).ValidReg L r P) (hv' : (scRuns T).ValidReg L r' P)
    (hu : (scRuns T).ValidReg L u P) :
    PoolLeAtR (CTm.choice r r') u P ↔ PoolLeAtR r u P ∧ PoolLeAtR r' u P :=
  RunChoice.poolLeAt_choice_runs_iff hE hI hW1 hnb hL hv hv' hu

/-- The original choice elimination rule on runs. -/
theorem _root_.SSA.Designated.SC.PoolLeAtR.choice_runs
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    (hL : ∀ a, I.mach.LocalAct a)
    (hv : (scRuns T).ValidReg L r P) (hv' : (scRuns T).ValidReg L r' P)
    (h : PoolLeAtR r r' P) : PoolLeAtR (CTm.choice r r') r' P :=
  RunChoice.choice_runs hE hI hW1 hnb hL hv hv' h

/-- On two valid regions, the absorption equation is precisely directional refinement. -/
theorem poolEqAt_choice_runs_iff
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    (hL : ∀ a, I.mach.LocalAct a)
    (hv : (scRuns T).ValidReg L r P) (hv' : (scRuns T).ValidReg L r' P) :
    PoolEqAtR (CTm.choice r r') r' P ↔ PoolLeAtR r r' P :=
  RunChoice.poolEqAt_choice_runs_iff hE hI hW1 hnb hL hv hv'

end Ref
end SSA.Designated
