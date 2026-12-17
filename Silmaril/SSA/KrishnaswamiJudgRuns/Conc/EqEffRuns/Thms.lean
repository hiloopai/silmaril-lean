module

public import Silmaril.SSA.KrishnaswamiJudgRuns.Conc.EqEffRuns.Defs
import Silmaril.Proofs.SSA.KrishnaswamiJudgRuns.Conc.EqEffRuns

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqEffRuns.lean
   Revision 49fd2e6a887431e970d0ac7d1bf321a7ff42da72.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-judg-runs.md. -/

@[expose] public section

namespace SSA.Designated.Ref

open _root_.SSA.Ref _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ}

variable {E : EqSemRuns T} {Es : EffSem I} {l k : S.LTy} {L : LTyR T.parts Γ l}

/-- (T4) (b) is (T4) (b) at each of the three predicates. -/
theorem _root_.SSA.SC.EqSemRuns.keepsEff_iff : E.KeepsEff Es ↔ ∀ π, E.KeepsEffAt Es π := Iff.rfl

/-- Equal trees at a part of the calculus: the first is `π`-safe if the second is, from (T4) (b)
at `π`. -/
theorem _root_.SSA.SC.EffAt.of_eq_at_runs (hW1 : NomSepAlg.W1 𝔸 W) {π : Pred} (hK : E.KeepsEffAt Es π)
    {γ : I.env Γ} {D : Finset 𝔸} {c c' : T.Tr (I.lab l)} {q : LPart 𝔸 W T.Fml}
    (hc : Supports (↑D : Set 𝔸) c) (hc' : Supports (↑D : Set 𝔸) c') (hq : supp q.1 ⊆ D)
    (he : RelAtRuns E L γ D c c' q) (h : EffAt Es π L γ D c' q) : EffAt Es π L γ D c q :=
  JudgRunsProofs.EffAt.of_eq_at_runs hW1 hK hc hc' hq he h

/-- (T4) (c), for regions, from (T4) (b) at the predicates that the effect has: the first of two
equal regions has the effect clause of the second. -/
theorem _root_.SSA.SC.CEffReg.of_eq_at_runs (hW1 : NomSepAlg.W1 𝔸 W) {δ : Fx}
    (hK : ∀ π, δ.has π → E.KeepsEffAt Es π) {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ}
    (he : CEqRegRuns E L r r' P) (h : CEffReg Es L r' P δ) : CEffReg Es L r P δ :=
  JudgRunsProofs.CEffReg.of_eq_at_runs hW1 hK he h

/-- Equal trees at a part of the calculus: the first is `π`-safe if the second is. -/
theorem _root_.SSA.SC.EffAt.of_eq_runs (hW1 : NomSepAlg.W1 𝔸 W) (hK : E.KeepsEff Es) {π : Pred}
    {γ : I.env Γ}
    {D : Finset 𝔸} {c c' : T.Tr (I.lab l)} {q : LPart 𝔸 W T.Fml}
    (hc : Supports (↑D : Set 𝔸) c) (hc' : Supports (↑D : Set 𝔸) c') (hq : supp q.1 ⊆ D)
    (he : RelAtRuns E L γ D c c' q) (h : EffAt Es π L γ D c' q) : EffAt Es π L γ D c q :=
  JudgRunsProofs.EffAt.of_eq_runs hW1 hK hc hc' hq he h

/-- (T4) (c), for regions: the first of two equal regions has the effect clause of the second. -/
theorem _root_.SSA.SC.CEffReg.of_eq_runs (hW1 : NomSepAlg.W1 𝔸 W) (hK : E.KeepsEff Es)
    {r r' : CTm T Γ ξ l .reg}
    {P : CAssn T Γ} {δ : Fx} (he : CEqRegRuns E L r r' P) (h : CEffReg Es L r' P δ) :
    CEffReg Es L r P δ :=
  _root_.SSA.SC.CEffReg.of_eq_at_runs hW1 (fun π _ => hK π) he h

/-- (T4) (c), for label terms: the first of two equal label terms has the effect clause of the
second. -/
theorem _root_.SSA.SC.CEffLab.of_eq_runs (hW1 : NomSepAlg.W1 𝔸 W) (hK : E.KeepsEff Es)
    {t t' : CTm T Γ ξ l (.lab k)}
    {M : LTyR T.parts Γ k} (he : CEqLabRuns E L t t' M) (h : CEffLab Es L t' M) :
    CEffLab Es L t M :=
  JudgRunsProofs.CEffLab.of_eq_runs hW1 hK he h

end SSA.Designated.Ref

namespace SSA.Designated.SC.EqSemRuns
export _root_.SSA.SC.EqSemRuns (keepsEff_iff)
end SSA.Designated.SC.EqSemRuns

namespace SSA.SC.EffAt
end SSA.SC.EffAt

namespace SSA.Designated.SC.EffAt
export _root_.SSA.SC.EffAt (of_eq_at_runs of_eq_runs)
end SSA.Designated.SC.EffAt

namespace SSA.SC.CEffReg
end SSA.SC.CEffReg

namespace SSA.Designated.SC.CEffReg
export _root_.SSA.SC.CEffReg (of_eq_at_runs of_eq_runs)
end SSA.Designated.SC.CEffReg

namespace SSA.SC.CEffLab
end SSA.SC.CEffLab

namespace SSA.Designated.SC.CEffLab
export _root_.SSA.SC.CEffLab (of_eq_runs)
end SSA.Designated.SC.CEffLab
