module

public import Silmaril.SSA.KrishnaswamiTotalMode.SC.Defs
public import Silmaril.SSA.KrishnaswamiStartedTotal.Conc.TotClSafety.Defs
public import Silmaril.SSA.KrishnaswamiTotalSound.Thread.PoolLawGoals.Defs

/-!
[**Neel Krishnaswami**](../../../../../NOTICES/KrishnaswamiSSA/README.md), *ssa-v2*,
`lean/SSA/SC/Conc/TotClSound.lean` at
`933cfb5aff9ca6264a259df42209cfcd84a2c1f3`.
See the [guarded SC guide](../../../../../docs/ssa/ssa-v2/krishnaswami-started-sc.md).

Total typings select the guarded hereditary relation. The carrier,
effects, level interpretation and partial semantics are shared.
-/

@[expose] public section

namespace SSA.V933cfb5a.Ref

export SSA.Vff77e904.Ref (CEffAlg CJudg CLaw)
export SSA.Va743ddf4.Ref (CDer CDerOn CEq CStep)
export SSA.V5f8fd950.Ref (scTotCl scTotClSafety scRunsTotClSafety)

namespace CJudg

export SSA.TotalMode.Ref.CJudg (SafeLvl ValidLvl SemLvl)
export SSA.Vff77e904.Ref.CJudg (Eff SafeIn SemIn)
export SSA.V8360033b.Ref.CJudg (SafeT ValidT)

open Designated Designated.Ref Designated.SC
open Nom SepAlg
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes}
  {𝒩 : S.ThrDes} {W : Type} [NomSepAlg 𝔸 W] {I : Model 𝔸 𝒟 W}
  {T : ThrModel I.toInterpretation 𝒩} {𝓔 : V933cfb5a.Ref.CEffAlg T}

/-- Partial typings and both sides of equations use validity on runs.
Total regions and labels use the hereditary lower closure of total triples. -/
def Safe : V933cfb5a.Ref.CJudg T 𝓔 → Prop
  | .reg .part L r P _ => (scRuns T).ValidReg L r P
  | .reg .tot L r P _ => (scTotCl T).ValidReg L r P
  | .lab .part L t M => (scRuns T).ValidLab L t M
  | .lab .tot L t M => (scTotCl T).ValidLab L t M
  | .eqReg _ L r r' P => (scRuns T).ValidReg L r P ∧ (scRuns T).ValidReg L r' P
  | .eqLab _ L t t' M => (scRuns T).ValidLab L t M ∧ (scRuns T).ValidLab L t' M

/-- The new safety clause and the unchanged effect clause. -/
def Valid (j : V933cfb5a.Ref.CJudg T 𝓔) : Prop := Safe j ∧ j.Eff

/-- Interpret a typing by validity and an equation by the equality at its own flag. -/
def Sem (E : Bool → EqSemRuns T) : V933cfb5a.Ref.CJudg T 𝓔 → Prop
  | .eqReg b L r r' P => CEqRegRuns (E b) L r r' P
  | .eqLab b L t t' M => CEqLabRuns (E b) L t t' M
  | j@(.reg _ _ _ _ _) => Valid j
  | j@(.lab _ _ _ _) => Valid j

end CJudg

open Designated Designated.Ref Designated.SC Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg 𝔸 W] {I : Model 𝔸 𝒟 W}

/-- Every local region with guarded total validity has the original pointwise
triples. The fork laws below need only the weaker conclusion at fitting starts. -/
def TotClLocalEnds (T : ThrModel I.toInterpretation 𝒩) : Prop :=
  ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {d : CTm T Γ ξ l .reg}
    {F : CAssn T Γ}, d.Local → (scTotCl T).ValidReg L d F → Vaa55df56.Ref.CTotEnds d F

end SSA.V933cfb5a.Ref
