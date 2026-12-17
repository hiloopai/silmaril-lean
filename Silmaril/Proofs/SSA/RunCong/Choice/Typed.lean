module

public import Silmaril.SSA.RunCong.Choice.Order.Thms
public import Silmaril.SSA.RunCong.Interface.Thms

/-!
Typed run equality and the two characterizations of refinement.

Neel Krishnaswami, *ssa-v2*, notes/concurrent/refinement.md §4.15, row 8,
at 212a869c4e9041f8e76f2ae708ad5dfabe25f039. Silmaril extension, 17 December 2026.
-/

public section

namespace SSA.Designated

open _root_.SSA.Ref _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg 𝔸 W] {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
  {r r' u v : CTm T Γ ξ l .reg} {P : CAssn T Γ}

theorem RunChoice.ceqReg_pool_runs_iff (hW1 : NomSepAlg.W1 𝔸 W) :
    PoolRelRuns.Reg L r r' P ↔
      (scRuns T).ValidReg L r P ∧ (scRuns T).ValidReg L r' P ∧ PoolEqAtR r r' P := by
  constructor
  · intro h
    refine ⟨h.valid, h.symm.valid, fun γ q hq D hg hp => ?_⟩
    have eq := (h γ q hq D hg hp).equiv
    exact ⟨⟨eq.1.shows, eq.1.stuck⟩, ⟨eq.2.shows, eq.2.stuck⟩⟩
  · rintro ⟨hv, hv', he⟩ γ q hq D hg hp
    obtain ⟨hl, hr⟩ := poolEqAtR_iff_le.1 he
    exact ⟨Pool.ValidRuns.names hW1 (hv γ q hq D hg hp), Pool.ValidRuns.names hW1 (hv' γ q hq D hg hp),
      hl.leR_runs hv hv' γ q hq D hg hp, hr.leR_runs hv' hv γ q hq D hg hp⟩

theorem RunChoice.ceqReg
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    (h : AgreeAtRuns r r' P) (hv : (scRuns T).ValidReg L r P) (hv' : (scRuns T).ValidReg L r' P) :
    PoolRelRuns.Reg L r r' P :=
  (RunChoice.ceqReg_pool_runs_iff hW1).2 ⟨hv, hv', h.poolEqAt hE hI hW1 hnb hv hv'⟩

theorem RunChoice.ceqReg_pool_runs_le_iff
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hnb : ∀ a w, I.mach.step a w ≠ some ∅) (hL : ∀ a, I.mach.LocalAct a) :
    PoolRelRuns.Reg L (CTm.choice r r') r' P ↔
      (scRuns T).ValidReg L r P ∧ (scRuns T).ValidReg L r' P ∧ PoolLeAtR r r' P := by
  rw [RunChoice.ceqReg_pool_runs_iff hW1, cValidReg_choice_runs_iff]
  constructor
  · rintro ⟨⟨hv, _⟩, hv', eq⟩
    exact ⟨hv, hv', (poolEqAt_choice_runs_iff hE hI hW1 hnb hL hv hv').1 eq⟩
  · rintro ⟨hv, hv', le⟩
    exact ⟨⟨hv, hv'⟩, hv', (poolEqAt_choice_runs_iff hE hI hW1 hnb hL hv hv').2 le⟩

theorem RunChoice.ceqReg_pool_runs_le_iff'
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hnb : ∀ a w, I.mach.step a w ≠ some ∅) (hL : ∀ a, I.mach.LocalAct a) :
    PoolRelRuns.Reg L (CTm.choice r r') r' P ↔
      (scRuns T).ValidReg L r P ∧ (scRuns T).ValidReg L r' P ∧ RunEffects.RegLe r r' P := by
  rw [RunChoice.ceqReg_pool_runs_le_iff hE hI hW1 hnb hL]
  constructor
  · exact fun ⟨hv, hv', le⟩ => ⟨hv, hv', le.leR_runs hv hv'⟩
  · rintro ⟨hv, hv', le⟩
    exact ⟨hv, hv', fun γ q hq D hg hp =>
      ⟨(le γ q hq D hg hp).shows, (le γ q hq D hg hp).stuck⟩⟩

theorem RunChoice.ceqReg_pool_runs_iff_le
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hnb : ∀ a w, I.mach.step a w ≠ some ∅) (hL : ∀ a, I.mach.LocalAct a) :
    PoolRelRuns.Reg L r r' P ↔
      PoolRelRuns.Reg L (CTm.choice r r') r' P ∧ PoolRelRuns.Reg L (CTm.choice r' r) r P := by
  rw [RunChoice.ceqReg_pool_runs_iff hW1, RunChoice.ceqReg_pool_runs_le_iff hE hI hW1 hnb hL,
    RunChoice.ceqReg_pool_runs_le_iff hE hI hW1 hnb hL, poolEqAtR_iff_le]
  exact ⟨fun ⟨hv, hv', h, h'⟩ => ⟨⟨hv, hv', h⟩, hv', hv, h'⟩,
    fun ⟨⟨hv, hv', h⟩, _, _, h'⟩ => ⟨hv, hv', h, h'⟩⟩

theorem RunChoice.choice
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (a : PoolRelRuns.Reg L r u P) (b : PoolRelRuns.Reg L r' v P) :
    PoolRelRuns.Reg L (CTm.choice r r') (CTm.choice u v) P := fun γ q hq D hg hp => by
  have h₁ := a γ q hq D hg hp
  have h₂ := b γ q hq D hg hp
  rw [CTm.den_choice, CTm.den_choice]
  exact ⟨I.flipS.validRuns_choice h₁.1 h₂.1, I.flipS.validRuns_choice h₁.2.1 h₂.2.1,
    Pool.EquivR.choice_runs I.flipS hW1 (Model.mt_persAct hL hW1) (Model.mt_equivariant hE)
      (Model.mt_noInvent hI hW1) T.sem_smul h₁.2.2 h₂.2.2⟩

end Ref
end SSA.Designated
