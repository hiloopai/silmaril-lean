module

public import Silmaril.SSA.Krishnaswami.Conc.Judg.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.Step.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.Thread.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.Ex.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.StepTot.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.ThreadTot.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.EffAlg.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.EffStep.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.EffThread.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.EffRo.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.EffEx.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Judg.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W}

/-- The forms of judgement.  `μ` is the mode of a typing.  `b` is the flag of an equation: `true`
where the laws of threads and locks may be used. -/
inductive CJudgRev (T : ThrModel I) (𝓔 : CEffAlgRev T) : Type
  /-- `Γ | k : L ⊢ᵐ r : P ! ε` -/
  | reg (μ : Mode) {Γ : Ctx S} {l : S.LTy} (L : LTyR T.parts Γ l) (r : CTm T Γ l .reg)
      (P : CAssn T Γ) (ε : 𝓔.E Γ)
  /-- `Γ | k : L ⊢ᵐ t : M` -/
  | lab (μ : Mode) {Γ : Ctx S} {l k : S.LTy} (L : LTyR T.parts Γ l) (t : CTm T Γ l (.lab k))
      (M : LTyR T.parts Γ k)
  /-- `Γ | k : L ⊢ r = r' : P` -/
  | eqReg (b : Bool) {Γ : Ctx S} {l : S.LTy} (L : LTyR T.parts Γ l) (r r' : CTm T Γ l .reg)
      (P : CAssn T Γ)
  /-- `Γ | k : L ⊢ t = t' : M` -/
  | eqLab (b : Bool) {Γ : Ctx S} {l k : S.LTy} (L : LTyR T.parts Γ l)
      (t t' : CTm T Γ l (.lab k)) (M : LTyR T.parts Γ k)

variable {T : ThrModel I} {𝓔 : CEffAlgRev T}

/-- The safety clause of a judgement.  For an equation: both sides are valid. -/
def CJudgRev.Safe : CJudgRev T 𝓔 → Prop
  | .reg .part L r P _ => CValidRegRev L r P
  | .reg .tot L r P _ => CValidRegTRev L r P
  | .lab .part L t M => CValidLabRev L t M
  | .lab .tot L t M => CValidLabTRev L t M
  | .eqReg _ L r r' P => CValidRegRev L r P ∧ CValidRegRev L r' P
  | .eqLab _ L t t' M => CValidLabRev L t M ∧ CValidLabRev L t' M

/-- The effect clause of a judgement.  It does not depend on the mode.  An equation has none. -/
def CJudgRev.Eff (Es : EffSem I) : CJudgRev T 𝓔 → Prop
  | .reg _ L r P ε => CEffRegRev Es L r P (𝓔.fx ε)
  | .lab _ L t M => CEffLabRev Es L t M
  | .eqReg _ _ _ _ _ => True
  | .eqLab _ _ _ _ _ => True

/-- The meaning of a judgement, as far as it does not depend on an equality of thread trees. -/
def CJudgRev.Valid (Es : EffSem I) (j : CJudgRev T 𝓔) : Prop := j.Safe ∧ j.Eff Es

end Ref

end SSA
