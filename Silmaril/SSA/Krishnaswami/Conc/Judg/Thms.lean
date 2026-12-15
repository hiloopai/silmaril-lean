module

public import Silmaril.SSA.Krishnaswami.Conc.Step.Thms
public import Silmaril.SSA.Krishnaswami.Conc.Thread.Thms
public import Silmaril.SSA.Krishnaswami.Conc.Ex.Thms
public import Silmaril.SSA.Krishnaswami.Conc.StepTot.Thms
public import Silmaril.SSA.Krishnaswami.Conc.ThreadTot.Thms
public import Silmaril.SSA.Krishnaswami.Conc.EffAlg.Thms
public import Silmaril.SSA.Krishnaswami.Conc.EffStep.Thms
public import Silmaril.SSA.Krishnaswami.Conc.EffThread.Thms
public import Silmaril.SSA.Krishnaswami.Conc.EffRo.Thms
public import Silmaril.SSA.Krishnaswami.Conc.EffEx.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Judg.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The judgements of the concurrent calculus (notes/concurrent/syntax.md §2, equations.md 4.1)

Typing and equality are defined together (theorems.md (S10)), so they are judgements of one type.

* `CJudg T 𝓔`: the four forms of judgement.  The two of typing, each in a mode: a region has an
  effect, and the effect of a label is in its type.  The two of equality: an equation has no mode
  and no effect, and it has a flag, which is `true` where the laws of threads and locks may be used
  (equations.md 4.12); an equation at `false` is "derived without a law of threads".
* `CJudg.Safe`: the safety clause, which is `Conc/Valid.lean` in the partial mode and
  `Conc/ValidTot.lean` in the total mode.  For an equation: both sides are valid, in the partial
  mode.  `CJudg.Eff`: the effect clause of `Conc/EffValid.lean`, the same in both modes; an equation
  has none.  `CJudg.Valid`: both.

What an equation says of its two sides beyond their validity depends on an equality of thread
trees: `CJudg.Sem`, `Conc/Sound.lean`.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W}

/-- The forms of judgement.  `μ` is the mode of a typing.  `b` is the flag of an equation: `true`
where the laws of threads and locks may be used. -/
inductive CJudg (T : ThrModel I) (𝓔 : CEffAlg T) : Type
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

variable {T : ThrModel I} {𝓔 : CEffAlg T}

/-- The safety clause of a judgement.  For an equation: both sides are valid. -/
def CJudg.Safe : CJudg T 𝓔 → Prop
  | .reg .part L r P _ => CValidReg L r P
  | .reg .tot L r P _ => CValidRegT L r P
  | .lab .part L t M => CValidLab L t M
  | .lab .tot L t M => CValidLabT L t M
  | .eqReg _ L r r' P => CValidReg L r P ∧ CValidReg L r' P
  | .eqLab _ L t t' M => CValidLab L t M ∧ CValidLab L t' M

/-- The effect clause of a judgement.  It does not depend on the mode.  An equation has none. -/
def CJudg.Eff (Es : EffSem I) : CJudg T 𝓔 → Prop
  | .reg _ L r P ε => CEffReg Es L r P (𝓔.fx ε)
  | .lab _ L t M => CEffLab Es L t M
  | .eqReg _ _ _ _ _ => True
  | .eqLab _ _ _ _ _ => True

/-- The meaning of a judgement, as far as it does not depend on an equality of thread trees. -/
def CJudg.Valid (Es : EffSem I) (j : CJudg T 𝓔) : Prop := j.Safe ∧ j.Eff Es

end Ref

end SSA
