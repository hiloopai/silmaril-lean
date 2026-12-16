module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqEff.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqEff.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S}

variable {E : EqSemD16 T} {Es : EffSemD16 I} {l k : S.LTy} {L : LTyRD16 T.parts Γ l}

theorem CEffRegD16.proof_of_eq_at (hW1 : NomSepAlg.W1 𝔸 W) {δ : Fx}
    (hK : ∀ π, δ.has π → E.KeepsEffAt Es π) {r r' : CTmD16 T Γ l .reg} {P : CAssnD16 T Γ}
    (he : CEqRegD16 E L r r' P) (h : CEffRegD16 Es L r' P δ) : CEffRegD16 Es L r P δ :=
  fun π hπ γ q hq D hD hqD =>
    EffAtD16.of_eq_at hW1 (hK π hπ) (supports_mono hD (CTmD16.supports_den r γ))
      (supports_mono hD (CTmD16.supports_den r' γ)) hqD (he γ q hq D hD hqD)
      (h π hπ γ q hq D hD hqD)

theorem EffAtD16.proof_of_eq (hW1 : NomSepAlg.W1 𝔸 W) (hK : E.KeepsEff Es) {π : Pred} {γ : I.env Γ}
    {D : Finset 𝔸} {c c' : T.Tr (I.lab l)} {q : LPart 𝔸 W T.Fml}
    (hc : Supports (↑D : Set 𝔸) c) (hc' : Supports (↑D : Set 𝔸) c') (hq : supp q.1 ⊆ D)
    (he : RelAtD16 E L γ D c c' q) (h : EffAtD16 Es π L γ D c' q) : EffAtD16 Es π L γ D c q :=
  EffAtD16.of_eq_at hW1 (hK π) hc hc' hq he h

theorem CEffLabD16.proof_of_eq (hW1 : NomSepAlg.W1 𝔸 W) (hK : E.KeepsEff Es) {t t' : CTmD16 T Γ l (.lab k)}
    {M : LTyRD16 T.parts Γ k} (he : CEqLabD16 E L t t' M) (h : CEffLabD16 Es L t' M) :
    CEffLabD16 Es L t M := fun π γ e hπ q hq D hD hqD =>
  EffAtD16.proof_of_eq hW1 hK (supports_mono hD ((CTmD16.funSupports_den t γ).apply e))
    (supports_mono hD ((CTmD16.funSupports_den t' γ).apply e)) hqD (he γ e q hq D hD hqD)
    (h π γ e hπ q hq D hD hqD)

end Ref

end SSA
