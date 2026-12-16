module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.Judg.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.Step.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.Thread.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.Ex.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.StepTot.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.ThreadTot.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EffAlg.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EffStep.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EffThread.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EffRo.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EffEx.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Judg.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W}

/-- The forms of judgement.  `μ` is the mode of a typing.  `b` is the flag of an equation: `true`
where the laws of threads and locks may be used. -/
inductive CJudgD16 (T : ThrModelD16 I) (𝓔 : CEffAlgD16 T) : Type
  /-- `Γ | k : L ⊢ᵐ r : P ! ε` -/
  | reg (μ : Mode) {Γ : Ctx S} {l : S.LTy} (L : LTyRD16 T.parts Γ l) (r : CTmD16 T Γ l .reg)
      (P : CAssnD16 T Γ) (ε : 𝓔.E Γ)
  /-- `Γ | k : L ⊢ᵐ t : M` -/
  | lab (μ : Mode) {Γ : Ctx S} {l k : S.LTy} (L : LTyRD16 T.parts Γ l) (t : CTmD16 T Γ l (.lab k))
      (M : LTyRD16 T.parts Γ k)
  /-- `Γ | k : L ⊢ r = r' : P` -/
  | eqReg (b : Bool) {Γ : Ctx S} {l : S.LTy} (L : LTyRD16 T.parts Γ l) (r r' : CTmD16 T Γ l .reg)
      (P : CAssnD16 T Γ)
  /-- `Γ | k : L ⊢ t = t' : M` -/
  | eqLab (b : Bool) {Γ : Ctx S} {l k : S.LTy} (L : LTyRD16 T.parts Γ l)
      (t t' : CTmD16 T Γ l (.lab k)) (M : LTyRD16 T.parts Γ k)

variable {T : ThrModelD16 I} {𝓔 : CEffAlgD16 T}

/-- The safety clause of a judgement.  For an equation: both sides are valid. -/
def CJudgD16.Safe : CJudgD16 T 𝓔 → Prop
  | .reg .part L r P _ => CValidRegD16 L r P
  | .reg .tot L r P _ => CValidRegTD16 L r P
  | .lab .part L t M => CValidLabD16 L t M
  | .lab .tot L t M => CValidLabTD16 L t M
  | .eqReg _ L r r' P => CValidRegD16 L r P ∧ CValidRegD16 L r' P
  | .eqLab _ L t t' M => CValidLabD16 L t M ∧ CValidLabD16 L t' M

/-- The effect clause of a judgement.  It does not depend on the mode.  An equation has none. -/
def CJudgD16.Eff (Es : EffSemD16 I) : CJudgD16 T 𝓔 → Prop
  | .reg _ L r P ε => CEffRegD16 Es L r P (𝓔.fx ε)
  | .lab _ L t M => CEffLabD16 Es L t M
  | .eqReg _ _ _ _ _ => True
  | .eqLab _ _ _ _ _ => True

/-- The meaning of a judgement, as far as it does not depend on an equality of thread trees. -/
def CJudgD16.Valid (Es : EffSemD16 I) (j : CJudgD16 T 𝓔) : Prop := j.Safe ∧ j.Eff Es

end Ref

end SSA
