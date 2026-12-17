module

public import Silmaril.SSA.KrishnaswamiForkRuns.Conc.EffOrderForkRuns.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EffOrderForkRuns.lean
   Revision e04d168ec2635047a28e811ac3a9ae083c458cab. See NOTICES/KrishnaswamiSSA/README.md. -/

public section

namespace SSA.V4b3f8f5b.Ref

open _root_.SSA.Designated _root_.SSA.Designated.Ref _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ}
  {l : S.LTy} {L : LTyR T.parts Γ l}

theorem proof_effR_forkJoin_runs (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {P₀ : CAssn T Γ}
    (P Q : FmlIn T Γ) (c : CTm T Γ ξ (.arr .unit) .reg) (r : CTm T Γ ξ l .reg)
    (hv : (scRuns T).ValidReg L (.fork P Q c (.join (.var .z) r.wk)) P₀)
    (hv' : (scRuns T).ValidReg L (.slet (.lam r.wk) c) P₀) {δ : Fx}
    (h : SC.CEffRegR L (.slet (.lam r.wk) c) P₀ δ) :
    SC.CEffRegR L (.fork P Q c (.join (.var .z) r.wk)) P₀ δ := by
  refine SC.CEffRegR.of_le hW1 (fun γ q hq D hD hqD => ?_) h
  have s := SSA.Ref.validRuns_any (hv γ q hq D hD hqD)
  have s' := SSA.Ref.validRuns_any (hv' γ q hq D hD hqD)
  rw [den_forkJoin] at s ⊢
  rw [den_seq_wk] at s' ⊢
  exact (poolLawRuns_forkJoin hE hW1 (P.at γ) (Q.at γ) (c.den γ) (r.den γ)
    (CTm.den_childStops c γ) D q.1 hqD s s').1

end SSA.V4b3f8f5b.Ref
