module

public import Silmaril.SSA.KrishnaswamiSyntax.Conc.EqEff.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqEff.lean
   Revision 146c6de8f986ac823e6d6bff7aee3a5f86d5a283. See docs/ssa/ssa-v2/krishnaswami-syntax.md. -/

public section

namespace SSA.Interpreted

open _root_.SSA.Ref

open SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I.toInterpretation} {Γ : Ctx S} {ξ : Comp Γ}

variable {E : EqSem T} {Es : EffSem I} {l k : S.LTy} {L : LTyR T.parts Γ l}

theorem _root_.SSA.Interpreted.SC.CEffReg.proof_of_eq_at (hW1 : NomSepAlg.W1 𝔸 W) {δ : Fx}
    (hK : ∀ π, δ.has π → E.KeepsEffAt Es π) {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ}
    (he : CEqReg E L r r' P) (h : CEffReg Es L r' P δ) : CEffReg Es L r P δ :=
  fun π hπ γ q hq D hD hqD =>
    EffAt.of_eq_at hW1 (hK π hπ) (supports_mono hD (CTm.supports_den r γ))
      (supports_mono hD (CTm.supports_den r' γ)) hqD (he γ q hq D hD hqD)
      (h π hπ γ q hq D hD hqD)

theorem _root_.SSA.Interpreted.SC.EffAt.proof_of_eq (hW1 : NomSepAlg.W1 𝔸 W) (hK : E.KeepsEff Es) {π : Pred}
    {γ : I.env Γ}
    {D : Finset 𝔸} {c c' : T.Tr (I.lab l)} {q : LPart 𝔸 W T.Fml}
    (hc : Supports (↑D : Set 𝔸) c) (hc' : Supports (↑D : Set 𝔸) c') (hq : supp q.1 ⊆ D)
    (he : RelAt E L γ D c c' q) (h : EffAt Es π L γ D c' q) : EffAt Es π L γ D c q :=
  EffAt.of_eq_at hW1 (hK π) hc hc' hq he h

theorem _root_.SSA.Interpreted.SC.CEffLab.proof_of_eq (hW1 : NomSepAlg.W1 𝔸 W) (hK : E.KeepsEff Es)
    {t t' : CTm T Γ ξ l (.lab k)}
    {M : LTyR T.parts Γ k} (he : CEqLab E L t t' M) (h : CEffLab Es L t' M) :
    CEffLab Es L t M := fun π γ e hπ q hq D hD hqD =>
  EffAt.proof_of_eq hW1 hK (supports_mono hD ((CTm.funSupports_den t γ).apply e))
    (supports_mono hD ((CTm.funSupports_den t' γ).apply e)) hqD (he γ e q hq D hD hqD)
    (h π γ e hπ q hq D hD hqD)

end Ref

end SSA.Interpreted
