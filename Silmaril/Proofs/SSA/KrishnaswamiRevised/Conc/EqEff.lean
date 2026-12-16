module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqEff.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqEff.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S}

variable {E : EqSemRev T} {Es : EffSem I} {l k : S.LTy} {L : LTyR T.parts Γ l}

theorem CEffRegRev.proof_of_eq_at (hW1 : NomSepAlg.W1 𝔸 W) {δ : Fx}
    (hK : ∀ π, δ.has π → E.KeepsEffAt Es π) {r r' : CTm T Γ l .reg} {P : CAssn T Γ}
    (he : CEqRegRev E L r r' P) (h : CEffRegRev Es L r' P δ) : CEffRegRev Es L r P δ :=
  fun π hπ γ q hq D hD hqD =>
    EffAtRev.of_eq_at hW1 (hK π hπ) (supports_mono hD (CTm.supports_den r γ))
      (supports_mono hD (CTm.supports_den r' γ)) hqD (he γ q hq D hD hqD)
      (h π hπ γ q hq D hD hqD)

theorem EffAtRev.proof_of_eq (hW1 : NomSepAlg.W1 𝔸 W) (hK : E.KeepsEff Es) {π : Pred} {γ : I.env Γ}
    {D : Finset 𝔸} {c c' : T.Tr (I.lab l)} {q : LPart 𝔸 W T.Fml}
    (hc : Supports (↑D : Set 𝔸) c) (hc' : Supports (↑D : Set 𝔸) c') (hq : supp q.1 ⊆ D)
    (he : RelAtRev E L γ D c c' q) (h : EffAtRev Es π L γ D c' q) : EffAtRev Es π L γ D c q :=
  EffAtRev.of_eq_at hW1 (hK π) hc hc' hq he h

theorem CEffLabRev.proof_of_eq (hW1 : NomSepAlg.W1 𝔸 W) (hK : E.KeepsEff Es) {t t' : CTm T Γ l (.lab k)}
    {M : LTyR T.parts Γ k} (he : CEqLabRev E L t t' M) (h : CEffLabRev Es L t' M) :
    CEffLabRev Es L t M := fun π γ e hπ q hq D hD hqD =>
  EffAtRev.proof_of_eq hW1 hK (supports_mono hD ((CTm.funSupports_den t γ).apply e))
    (supports_mono hD ((CTm.funSupports_den t' γ).apply e)) hqD (he γ e q hq D hD hqD)
    (h π γ e hπ q hq D hD hqD)

end Ref

end SSA
