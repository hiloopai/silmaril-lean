module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqEff.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Conc.EqEff

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqEff.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ}

variable {E : EqSem T} {Es : EffSem I} {l k : S.LTy} {L : LTyR T.parts Γ l}

/-- (T4) (c), for regions, from (T4) (b) at the predicates that the effect has: the first of two
equal regions has the effect clause of the second. -/
theorem _root_.SSA.Designated.SC.CEffReg.of_eq_at (hW1 : NomSepAlg.W1 𝔸 W) {δ : Fx}
    (hK : ∀ π, δ.has π → E.KeepsEffAt Es π) {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ}
    (he : CEqReg E L r r' P) (h : CEffReg Es L r' P δ) : CEffReg Es L r P δ :=
  _root_.SSA.Designated.SC.CEffReg.proof_of_eq_at hW1 hK he h

/-- Equal trees at a part of the calculus: the first is `π`-safe if the second is. -/
theorem _root_.SSA.Designated.SC.EffAt.of_eq (hW1 : NomSepAlg.W1 𝔸 W) (hK : E.KeepsEff Es) {π : Pred}
    {γ : I.env Γ}
    {D : Finset 𝔸} {c c' : T.Tr (I.lab l)} {q : LPart 𝔸 W T.Fml}
    (hc : Supports (↑D : Set 𝔸) c) (hc' : Supports (↑D : Set 𝔸) c') (hq : supp q.1 ⊆ D)
    (he : RelAt E L γ D c c' q) (h : EffAt Es π L γ D c' q) : EffAt Es π L γ D c q :=
  _root_.SSA.Designated.SC.EffAt.proof_of_eq hW1 hK hc hc' hq he h

/-- (T4) (c), for regions: the first of two equal regions has the effect clause of the second. -/
theorem _root_.SSA.Designated.SC.CEffReg.of_eq (hW1 : NomSepAlg.W1 𝔸 W) (hK : E.KeepsEff Es)
    {r r' : CTm T Γ ξ l .reg}
    {P : CAssn T Γ} {δ : Fx} (he : CEqReg E L r r' P) (h : CEffReg Es L r' P δ) :
    CEffReg Es L r P δ :=
  CEffReg.of_eq_at hW1 (fun π _ => hK π) he h

/-- (T4) (c), for label terms: the first of two equal label terms has the effect clause of the
second. -/
theorem _root_.SSA.Designated.SC.CEffLab.of_eq (hW1 : NomSepAlg.W1 𝔸 W) (hK : E.KeepsEff Es)
    {t t' : CTm T Γ ξ l (.lab k)}
    {M : LTyR T.parts Γ k} (he : CEqLab E L t t' M) (h : CEffLab Es L t' M) :
    CEffLab Es L t M :=
  _root_.SSA.Designated.SC.CEffLab.proof_of_eq hW1 hK he h

end Ref

end SSA.Designated
