module

public import Silmaril.SSA.KrishnaswamiJudgRuns.Conc.EqEffRuns.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqEffRuns.lean
   Revision 49fd2e6a887431e970d0ac7d1bf321a7ff42da72.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-judg-runs.md. -/

public section

namespace SSA.Designated.Ref

open _root_.SSA.Ref _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ}

variable {E : EqSemRuns T} {Es : EffSem I} {l k : S.LTy} {L : LTyR T.parts Γ l}

theorem JudgRunsProofs.EffAt.of_eq_at_runs (hW1 : NomSepAlg.W1 𝔸 W) {π : Pred} (hK : E.KeepsEffAt Es π)
    {γ : I.env Γ} {D : Finset 𝔸} {c c' : T.Tr (I.lab l)} {q : LPart 𝔸 W T.Fml}
    (hc : Supports (↑D : Set 𝔸) c) (hc' : Supports (↑D : Set 𝔸) c') (hq : supp q.1 ⊆ D)
    (he : RelAtRuns E L γ D c c' q) (h : EffAt Es π L γ D c' q) : EffAt Es π L γ D c q :=
  Machine.PiSafeRev.conseq
    (hK (postE_subset_postD L γ q.2 π) hc hc' hq he (h.names hW1 hq))
    (fun _ _ hy => hy.1) fun _ => subset_rfl

theorem JudgRunsProofs.CEffReg.of_eq_at_runs (hW1 : NomSepAlg.W1 𝔸 W) {δ : Fx}
    (hK : ∀ π, δ.has π → E.KeepsEffAt Es π) {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ}
    (he : CEqRegRuns E L r r' P) (h : CEffReg Es L r' P δ) : CEffReg Es L r P δ :=
  fun π hπ γ q hq D hD hqD =>
    JudgRunsProofs.EffAt.of_eq_at_runs hW1 (hK π hπ) (supports_mono hD (CTm.supports_den r γ))
      (supports_mono hD (CTm.supports_den r' γ)) hqD (he γ q hq D hD hqD)
      (h π hπ γ q hq D hD hqD)

theorem JudgRunsProofs.EffAt.of_eq_runs (hW1 : NomSepAlg.W1 𝔸 W) (hK : E.KeepsEff Es) {π : Pred}
    {γ : I.env Γ}
    {D : Finset 𝔸} {c c' : T.Tr (I.lab l)} {q : LPart 𝔸 W T.Fml}
    (hc : Supports (↑D : Set 𝔸) c) (hc' : Supports (↑D : Set 𝔸) c') (hq : supp q.1 ⊆ D)
    (he : RelAtRuns E L γ D c c' q) (h : EffAt Es π L γ D c' q) : EffAt Es π L γ D c q :=
  JudgRunsProofs.EffAt.of_eq_at_runs hW1 (hK π) hc hc' hq he h

theorem JudgRunsProofs.CEffLab.of_eq_runs (hW1 : NomSepAlg.W1 𝔸 W) (hK : E.KeepsEff Es)
    {t t' : CTm T Γ ξ l (.lab k)}
    {M : LTyR T.parts Γ k} (he : CEqLabRuns E L t t' M) (h : CEffLab Es L t' M) :
    CEffLab Es L t M := fun π γ e hπ q hq D hD hqD =>
  JudgRunsProofs.EffAt.of_eq_runs hW1 hK (supports_mono hD ((CTm.funSupports_den t γ).apply e))
    (supports_mono hD ((CTm.funSupports_den t' γ).apply e)) hqD (he γ e q hq D hD hqD)
    (h π γ e hπ q hq D hD hqD)

end SSA.Designated.Ref
