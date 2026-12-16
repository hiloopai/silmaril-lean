module

public import Silmaril.SSA.Krishnaswami.Conc.Eq.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.Rules.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Eq.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W}

variable {T : ThrModel I} {𝓔 : CEffAlgRev T}

/-- An equation with its flag, as a judgement. -/
@[reducible] def CEqJ.judgRev (b : Bool) : CEqJ T → CJudgRev T 𝓔
  | .reg L r r' P => .eqReg b L r r' P
  | .lab L t t' M => .eqLab b L t t' M

/-- The equations: the judgements of equality that are derivable.  `b` is `true` where the laws
of threads and locks may be used; `CEq Sg 𝓔 Ax false` is "derived without a law of threads"
(decision 23 of notes/lab-assertions-fork.md §9). -/
abbrev CEqRev (Sg : Specs I) (𝓔 : CEffAlgRev T) (Ax : CAx T) (b : Bool) (j : CEqJ T) : Prop :=
  CDerRev Sg 𝓔 Ax (j.judgRev b)

variable {Sg : Specs I} {Ax : CAx T}

/-- The rule `law`, with the typings that the law has as premises read as derivability. -/
theorem CDerRev.law' {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l}
    {r r' : CTm T Γ l .reg} {P : CAssn T Γ} {ε ε' : 𝓔.E Γ}
    (hl : CLawRev 𝓔 Ax (CDerRev Sg 𝓔 Ax) b L r r' P) (d : CDerRev Sg 𝓔 Ax (.reg .part L r P ε))
    (d' : CDerRev Sg 𝓔 Ax (.reg .part L r' P ε')) : CDerRev Sg 𝓔 Ax (.eqReg b L r r' P) :=
  .law hl (fun _ h => h) d d'

/-- A law is a law where the laws of threads are allowed. -/
theorem CLawRev.toTrue {Ty : CJudgRev T 𝓔 → Prop} {b : Bool} {Γ : Ctx S} {l : S.LTy}
    {L : LTyR T.parts Γ l} {r r' : CTm T Γ l .reg} {P : CAssn T Γ}
    (h : CLawRev 𝓔 Ax Ty b L r r' P) : CLawRev 𝓔 Ax Ty true L r r' P := by
  cases b with
  | false => exact h.thr
  | true => exact h

/-- The judgement with the laws of threads allowed: the flag of an equation is set. -/
def CJudgRev.thr : CJudgRev T 𝓔 → CJudgRev T 𝓔
  | .eqReg _ L r r' P => .eqReg true L r r' P
  | .eqLab _ L t t' M => .eqLab true L t t' M
  | j => j

/-- An equation derived without a law of threads is derived. -/
theorem CDerRev.thr {j : CJudgRev T 𝓔} (h : CDerRev Sg 𝓔 Ax j) : CDerRev Sg 𝓔 Ax j.thr := by
  induction h with
  | law hl h₁ h₂ h₃ => exact .law hl.toTrue h₁ h₂ h₃
  | _ => rule_by_tag SSA.Ref.CDerRev <;> assumption

/-- An equation derived without a law of threads is derived. -/
theorem CEqRev.thr {j : CEqJ T} (h : CEqRev Sg 𝓔 Ax false j) : CEqRev Sg 𝓔 Ax true j := by
  cases j <;> exact CDerRev.thr h

end Ref

end SSA
