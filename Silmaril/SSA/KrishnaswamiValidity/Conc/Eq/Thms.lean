module

public import Silmaril.SSA.Krishnaswami9BA.Conc.Eq.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.Rules.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/Eq.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

@[expose] public section

noncomputable section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W}

variable {T : ThrModelD16 I} {𝓔 : Graded.CEffAlg T}

/-- An equation with its flag, as a judgement. -/
@[reducible] def CEqJ9BA.judgGraded (b : Bool) : CEqJ9BA T → Graded.CJudg T 𝓔
  | .reg L r r' P => .eqReg b L r r' P
  | .lab L t t' M => .eqLab b L t t' M

/-- The equations: the judgements of equality that are derivable.  `b` is `true` where the laws
of threads and locks may be used; `CEq Sg 𝓔 Ax false` is "derived without a law of threads"
(decision 23 of notes/lab-assertions-fork.md §9). -/
abbrev Graded.CEq (Sg : SpecsD16 I) (𝓔 : Graded.CEffAlg T) (Ax : CAx9BA T) (b : Bool) (j : CEqJ9BA T) : Prop :=
  Graded.CDer Sg 𝓔 Ax (j.judgGraded b)

variable {Sg : SpecsD16 I} {Ax : CAx9BA T}

/-- The rule `law`, with the typings that the law has as premises read as derivability. -/
theorem Graded.CDer.law' {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l}
    {r r' : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ} {ε ε' : 𝓔.E Γ}
    (hl : Graded.CLaw 𝓔 Ax (Graded.CDer Sg 𝓔 Ax) b L r r' P) (d : Graded.CDer Sg 𝓔 Ax (.reg .part L r P ε))
    (d' : Graded.CDer Sg 𝓔 Ax (.reg .part L r' P ε')) : Graded.CDer Sg 𝓔 Ax (.eqReg b L r r' P) :=
  .law hl (fun _ h => h) d d'

/-- A law is a law where the laws of threads are allowed. -/
theorem Graded.CLaw.toTrue {Ty : Graded.CJudg T 𝓔 → Prop} {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}
    {L : LTyRD16 T.parts Γ l} {r r' : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ}
    (h : Graded.CLaw 𝓔 Ax Ty b L r r' P) : Graded.CLaw 𝓔 Ax Ty true L r r' P := by
  cases b with
  | false => exact h.thr
  | true => exact h

/-- The judgement with the laws of threads allowed: the flag of an equation is set. -/
def Graded.CJudg.thr : Graded.CJudg T 𝓔 → Graded.CJudg T 𝓔
  | .eqReg _ L r r' P => .eqReg true L r r' P
  | .eqLab _ L t t' M => .eqLab true L t t' M
  | j => j

/-- An equation derived without a law of threads is derived. -/
theorem Graded.CDer.thr {j : Graded.CJudg T 𝓔} (h : Graded.CDer Sg 𝓔 Ax j) : Graded.CDer Sg 𝓔 Ax j.thr := by
  induction h with
  | law hl h₁ h₂ h₃ => exact .law hl.toTrue h₁ h₂ h₃
  | _ => rule_by_tag SSA.Ref.Graded.CDer <;> assumption

/-- An equation derived without a law of threads is derived. -/
theorem Graded.CEq.thr {j : CEqJ9BA T} (h : Graded.CEq Sg 𝓔 Ax false j) : Graded.CEq Sg 𝓔 Ax true j := by
  cases j <;> exact Graded.CDer.thr h

end Ref

end SSA
