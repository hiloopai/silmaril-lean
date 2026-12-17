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

theorem forkJoin (he : I.mach.Equivariant) (U V : FmlIn T Γ)
    (c : CTm T Γ ξ (.arr .unit) .reg) (d : CTm T Γ ξ l .reg)
    (par : (scRuns T).ValidReg H (.fork U V c (.join (.var .z) d.wk)) P)
    (seq : (scRuns T).ValidReg H (.slet (.lam d.wk) c) P) :
    PoolRelRuns.Reg H (.fork U V c (.join (.var .z) d.wk)) (.slet (.lam d.wk) c) P := by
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
