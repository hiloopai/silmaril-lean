module

public import Silmaril.SSA.KrishnaswamiValidity.Conc.Eq.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Rules.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/Eq.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W}

/-- The forms of equation. -/
inductive CEqJ (T : ThrModel I 𝒩) : Type
  /-- `Γ | k : L ⊢ r = r' : P` -/
  | reg {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} (L : LTyR T.parts Γ l) (r r' : CTm T Γ ξ l .reg)
      (P : CAssn T Γ)
  /-- `Γ | k : L ⊢ t = t' : M` -/
  | lab {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} (L : LTyR T.parts Γ l) (t t' : CTm T Γ ξ l (.lab k))
      (M : LTyR T.parts Γ k)

variable {T : ThrModel I 𝒩} {𝓔 : CEffAlg T}

/-- An equation with its flag, as a judgement. -/
@[reducible] def CEqJ.judg (b : Bool) : CEqJ T → CJudg T 𝓔
  | .reg L r r' P => .eqReg b L r r' P
  | .lab L t t' M => .eqLab b L t t' M

/-- The equations: the judgements of equality that are derivable.  `b` is `true` where the laws
of threads and locks may be used; `CEq Sg 𝓔 Ax false` is "derived without a law of threads"
(decision 23 of notes/lab-assertions-fork.md §9). -/
abbrev CEq (Sg : Specs I) (𝓔 : CEffAlg T) (Ax : CAx T) (b : Bool) (j : CEqJ T) : Prop :=
  CDer Sg 𝓔 Ax (j.judg b)

variable {Sg : Specs I} {Ax : CAx T}

/-- The rule `law`, with the typings that the law has as premises read as derivability. -/
theorem CDer.law' {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
    {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε ε' : 𝓔.E Γ}
    (hl : CLaw 𝓔 Ax (CDer Sg 𝓔 Ax) b L r r' P) (d : CDer Sg 𝓔 Ax (.reg .part L r P ε))
    (d' : CDer Sg 𝓔 Ax (.reg .part L r' P ε')) : CDer Sg 𝓔 Ax (.eqReg b L r r' P) :=
  .law hl (fun _ h => h) d d'

/-- A law is a law where the laws of threads are allowed. -/
theorem CLaw.toTrue {Ty : CJudg T 𝓔 → Prop} {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}
    {L : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ}
    (h : CLaw 𝓔 Ax Ty b L r r' P) : CLaw 𝓔 Ax Ty true L r r' P := by
  cases b with
  | false => exact h.thr
  | true => exact h

/-- The judgement with the laws of threads allowed: the flag of an equation is set. -/
def CJudg.thr : CJudg T 𝓔 → CJudg T 𝓔
  | .eqReg _ L r r' P => .eqReg true L r r' P
  | .eqLab _ L t t' M => .eqLab true L t t' M
  | j => j

/-- An equation derived without a law of threads is derived. -/
theorem CDer.thr {j : CJudg T 𝓔} (h : CDer Sg 𝓔 Ax j) : CDer Sg 𝓔 Ax j.thr := by
  induction h with
  | law hl h₁ h₂ h₃ => exact .law hl.toTrue h₁ h₂ h₃
  | _ => rule_by_tag SSA.Designated.Ref.CDer <;> assumption

/-- An equation derived without a law of threads is derived. -/
theorem CEq.thr {j : CEqJ T} (h : CEq Sg 𝓔 Ax false j) : CEq Sg 𝓔 Ax true j := by
  cases j <;> exact CDer.thr h

end Ref

end SSA.Designated
