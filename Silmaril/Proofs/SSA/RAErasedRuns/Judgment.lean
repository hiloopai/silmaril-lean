module

public import Silmaril.SSA.RAErasedRuns.Defs
public import Silmaril.SSA.KrishnaswamiDetRuns.Conc.SoundRunsOrder.Defs

namespace SSA.RAErasedRuns.Proofs

open Designated Designated.Ref Designated.SC Nom SepAlg
open scoped ProdAlg

variable {A W Mem : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W] [NomSepAlg A Mem]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes} {I : Model A B W}
  (R : RAV.Over I.Mt Mem) {T : ThrModel I.toInterpretation N}
  {Sg : Specs I.toInterpretation} (hs : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
  {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {L : LTyR T.parts Γ l} {M : LTyR T.parts Γ k}
  {r u : CTm T Γ ξ l .reg} {t v : CTm T Γ ξ l (.lab k)} {P : CAssn T Γ}
  {𝓔 : CEffAlg T} {E : Bool → SSA.SC.EqSemRuns T} {j : CJudg T 𝓔}
  {Ax : CAx T} {K : Bool → SSA.Ref.CRuleD16 → Prop}

public theorem safe_iff : Specified.Ref.CJudg.SafeIn (safety R hs) j ↔ j.SafeRuns := by
  cases j with
  | reg μ _ _ _ _ =>
    cases μ
    · exact region_iff R
    · exact raTot_validReg_sc R
  | lab μ _ _ _ =>
    cases μ
    · exact label_iff R
    · exact raTot_validLab_sc R
  | eqReg => exact and_congr (region_iff R) (region_iff R)
  | eqLab => exact and_congr (label_iff R) (label_iff R)

public theorem sem_iff :
    V4b3f8f5b.Ref.CJudg.SemInOrder (safety R hs) E j ↔ V4b3f8f5b.Ref.CJudg.SemOrder E j := by
  cases j with
  | reg μ L r P ε => exact and_congr (safe_iff R hs (j := .reg μ L r P ε)) Iff.rfl
  | lab μ L t M => exact and_congr (safe_iff R hs (j := .lab (𝓔 := 𝓔) μ L t M)) Iff.rfl
  | eqReg => rfl
  | eqLab => rfl

end SSA.RAErasedRuns.Proofs
