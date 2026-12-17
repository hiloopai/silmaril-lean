module

public import Silmaril.SSA.RunEffects.ExitTags.Thms
public import Silmaril.SSA.RunCong.ThreadLaws.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.LawsRuns.Thms
public import Silmaril.SSA.RunCong.Interface.Defs

/-! T4 for Neel Krishnaswami's run effects. The fork-join proof
adapts his `effR_forkJoin` at `8534662a` to run-valid premises. -/

public section

namespace SSA.RunEffects.Judgment.Proofs

open SSA.Designated SSA.Designated.Ref SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Model A 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}

variable {L H : LTyR T.parts Γ l} {N : LTyR T.parts Γ k}
  {r r' : CTm T Γ ξ l .reg} {t t' : CTm T Γ ξ l (.lab k)}
  {P : CAssn T Γ} {δ : Fx}

variable (hw : NomSepAlg.W1 A W)
include hw

/-- T4 for region effects at any output stoup, independent of the stoup
under which the denotations were compared. -/
theorem effReg_iff (eq : PoolRelRuns.Reg H r r' P) :
    Reserved.CEffReg L r P δ ↔ Reserved.CEffReg L r' P δ := by
  exact ⟨Reserved.CEffReg.lower hw (fun γ q a D hd hk => (eq γ q a D hd hk).2.2.2),
    Reserved.CEffReg.lower hw (fun γ q a D hd hk => (eq γ q a D hd hk).2.2.1)⟩

/-- At a label the incoming value selects the promised predicates. -/
theorem effLab_iff (eq : PoolRelRuns.Lab H t t' N) :
    Reserved.CEffLab L t N ↔ Reserved.CEffLab L t' N := by
  exact ⟨Reserved.CEffLab.lower hw (fun γ e q a D hd hk => (eq γ e q a D hd hk).2.2.2),
    Reserved.CEffLab.lower hw (fun γ e q a D hd hk => (eq γ e q a D hd hk).2.2.1)⟩

theorem reg_iff (eq : PoolRelRuns.Reg H r r' P) :
    Reserved.Reg .part L r P δ ↔ Reserved.Reg .part L r' P δ := by
  exact ⟨Reserved.Reg.sub hw (fun γ q a D hd hk => (eq γ q a D hd hk).2.2.2),
    Reserved.Reg.sub hw (fun γ q a D hd hk => (eq γ q a D hd hk).2.2.1)⟩

theorem lab_iff (eq : PoolRelRuns.Lab H t t' N) :
    Reserved.Lab .part L t N ↔ Reserved.Lab .part L t' N := by
  exact ⟨Reserved.Lab.sub hw (fun γ e q a D hd hk => (eq γ e q a D hd hk).2.2.2),
    Reserved.Lab.sub hw (fun γ e q a D hd hk => (eq γ e q a D hd hk).2.2.1)⟩

/-- Immediate join inherits exactly the partial types of sequential execution.
Both sides need only be valid on runs. The common safety stoup may differ
from the output stoup of the inherited type. -/
theorem forkJoin_iff (he : I.mach.Equivariant) (U V : FmlIn T Γ)
    (c : CTm T Γ ξ (.arr .unit) .reg) (d : CTm T Γ ξ l .reg)
    (par : (scRuns T).ValidReg H (.fork U V c (.join (.var .z) d.wk)) P)
    (seq : (scRuns T).ValidReg H (.slet (.lam d.wk) c) P) :
    Reserved.Reg .part L (.fork U V c (.join (.var .z) d.wk)) P δ ↔
      Reserved.Reg .part L (.slet (.lam d.wk) c) P δ := by
  apply reg_iff hw (H := H)
  intro γ q a D hd hp
  have p := par γ q a D hd hp
  have s := seq γ q a D hd hp
  refine ⟨p.names hw, s.names hw, ?_⟩
  have pv := p.conseq (fun _ _ _ => Set.mem_univ _) (fun _ => subset_rfl)
  have sv := s.conseq (fun _ _ _ => Set.mem_univ _) (fun _ => subset_rfl)
  rw [den_forkJoin] at pv ⊢
  rw [den_seq_wk] at sv ⊢
  exact poolLaw_forkJoin_runs he hw (U.at γ) (V.at γ) (c.den γ) (d.den γ)
    (CTm.den_childStops c γ) D q.1 hp pv sv

end SSA.RunEffects.Judgment.Proofs
