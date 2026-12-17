module

public import Silmaril.SSA.KrishnaswamiHereditaryLaws.Conc.TotClSafety.Defs
public import Silmaril.SSA.KrishnaswamiSoundIn.SC.Conc.TotalMode.Defs
public import Silmaril.SSA.KrishnaswamiEqEffect.Generic.Calculus.Conc.MetaRules.Defs

/-!
[Neel Krishnaswami](../../../../NOTICES/KrishnaswamiSSA/README.md), *ssa-v2*,
`lean/SSA/SC/Conc/{JudgSemRuns,SoundRunsOrder,TotClSound}.lean`
at `1fa142a65bbc71a2af6027c6ee2c1b26ea4eb172`.

Decision 76 makes hereditary total validity the default. Only this namespace
selects that meaning. Write `TotalMode.Ref.CJudg.Safe j` explicitly because
the shared judgement type still has its original field notation.
-/

@[expose] public section

namespace SSA.TotalMode.Ref

export SSA.Vff77e904.Ref (CEffAlg CJudg CLaw)
export SSA.Va743ddf4.Ref (CDer CDerOn CEq CStep)
export SSA.Ref (scTotCl scRunsTotClSafety)

namespace CJudg

export SSA.Vff77e904.Ref.CJudg (Eff SafeIn SemIn ValidRunsSeg)
export SSA.V8360033b.Ref.CJudg (SafeT ValidT)

open Designated Designated.Ref Designated.SC
open Nom SepAlg
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes}
  {𝒩 : S.ThrDes} {W : Type} [NomSepAlg 𝔸 W] {I : Model 𝔸 𝒟 W}
  {T : ThrModel I.toInterpretation 𝒩} {𝓔 : TotalMode.Ref.CEffAlg T}

/-- In the previous reading a total typing requires a level-indexed total triple. -/
abbrev SafeLvl : TotalMode.Ref.CJudg T 𝓔 → Prop := Vff77e904.Ref.CJudg.Safe

/-- Level-indexed safety together with the effect on the order on runs. -/
abbrev ValidLvl (j : TotalMode.Ref.CJudg T 𝓔) : Prop := Vff77e904.Ref.CJudg.Valid j

/-- Use the level-indexed reading for typings and the selected equality for equations. -/
abbrev SemLvl (E : Bool → EqSemRuns T) : TotalMode.Ref.CJudg T 𝓔 → Prop :=
  Vff77e904.Ref.CJudg.Sem E

/-- Partial typings and both sides of equations use validity on runs.
Total regions and labels use the hereditary lower closure of total triples. -/
def Safe : TotalMode.Ref.CJudg T 𝓔 → Prop
  | .reg .part L r P _ => (scRuns T).ValidReg L r P
  | .reg .tot L r P _ => (scTotCl T).ValidReg L r P
  | .lab .part L t M => (scRuns T).ValidLab L t M
  | .lab .tot L t M => (scTotCl T).ValidLab L t M
  | .eqReg _ L r r' P => (scRuns T).ValidReg L r P ∧ (scRuns T).ValidReg L r' P
  | .eqLab _ L t t' M => (scRuns T).ValidLab L t M ∧ (scRuns T).ValidLab L t' M

/-- The new safety clause and the unchanged effect clause. -/
def Valid (j : TotalMode.Ref.CJudg T 𝓔) : Prop := Safe j ∧ j.Eff

/-- Interpret a typing by validity and an equation by the equality at its own flag. -/
def Sem (E : Bool → EqSemRuns T) : TotalMode.Ref.CJudg T 𝓔 → Prop
  | .eqReg b L r r' P => CEqRegRuns (E b) L r r' P
  | .eqLab b L t t' M => CEqLabRuns (E b) L t t' M
  | j@(.reg _ _ _ _ _) => Valid j
  | j@(.lab _ _ _ _) => Valid j

end CJudg
end SSA.TotalMode.Ref

namespace SSA.TotalMode.SC

/-! Short, explicit SC names that do not change field lookup on the shared carrier. -/

export SSA.TotalMode.Ref.CJudg (Safe Valid Sem SafeLvl ValidLvl SemLvl)

end SSA.TotalMode.SC
