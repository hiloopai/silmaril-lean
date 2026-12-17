module

public import Silmaril.SSA.RunCong.Choice.Order.Thms
public import Silmaril.SSA.RunCong.Interface.Thms
import Silmaril.Proofs.SSA.RunCong.Choice.Typed

/-!
Typed run equality and the two characterizations of refinement.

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

/-- Retain the original label post, including knowledge of the returned names,
when interpreting a pool equation. This applies also to the fourteen SC thread laws. -/
theorem ceqReg_pool_runs_iff (hW1 : NomSepAlg.W1 𝔸 W) :
    PoolRelRuns.Reg L r r' P ↔
      (scRuns T).ValidReg L r P ∧ (scRuns T).ValidReg L r' P ∧ PoolEqAtR r r' P :=
  RunChoice.ceqReg_pool_runs_iff hW1

/-- The first-segment bridge at the typed post. Neither locality nor loop congruence is needed. -/
theorem _root_.SSA.Designated.SC.AgreeAtRuns.ceqReg
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    (h : AgreeAtRuns r r' P) (hv : (scRuns T).ValidReg L r P) (hv' : (scRuns T).ValidReg L r' P) :
    PoolRelRuns.Reg L r r' P :=
  RunChoice.ceqReg hE hI hW1 hnb h hv hv'

/-- At the requested label post, absorption by the right branch means precisely
that both branches are valid on runs and the left refines the right. -/
theorem ceqReg_pool_runs_le_iff
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hnb : ∀ a w, I.mach.step a w ≠ some ∅) (hL : ∀ a, I.mach.LocalAct a) :
    PoolRelRuns.Reg L (CTm.choice r r') r' P ↔
      (scRuns T).ValidReg L r P ∧ (scRuns T).ValidReg L r' P ∧ PoolLeAtR r r' P :=
  RunChoice.ceqReg_pool_runs_le_iff hE hI hW1 hnb hL

/-- The same characterization with `Pool.LeRet` at every entry of the precondition. -/
theorem ceqReg_pool_runs_le_iff'
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hnb : ∀ a w, I.mach.step a w ≠ some ∅) (hL : ∀ a, I.mach.LocalAct a) :
    PoolRelRuns.Reg L (CTm.choice r r') r' P ↔
      (scRuns T).ValidReg L r P ∧ (scRuns T).ValidReg L r' P ∧ RunEffects.RegLe r r' P :=
  RunChoice.ceqReg_pool_runs_le_iff' hE hI hW1 hnb hL

/-- Typed equality is equivalent to the two directional absorption equations. -/
theorem ceqReg_pool_runs_iff_le
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hnb : ∀ a w, I.mach.step a w ≠ some ∅) (hL : ∀ a, I.mach.LocalAct a) :
    PoolRelRuns.Reg L r r' P ↔
      PoolRelRuns.Reg L (CTm.choice r r') r' P ∧ PoolRelRuns.Reg L (CTm.choice r' r) r P :=
  RunChoice.ceqReg_pool_runs_iff_le hE hI hW1 hnb hL

/-- Both branches of a typed choice can be changed simultaneously.
This congruence does not require nonblocking. -/
theorem _root_.SSA.Designated.SC.PoolRelRuns.Reg.choice
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (a : PoolRelRuns.Reg L r u P) (b : PoolRelRuns.Reg L r' v P) :
    PoolRelRuns.Reg L (CTm.choice r r') (CTm.choice u v) P :=
  RunChoice.choice hE hI hW1 hL a b

end Ref
end SSA.Designated
