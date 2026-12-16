module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.Eq.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.Rules.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Eq.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

noncomputable section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W}

/-- The forms of equation. -/
inductive CEqJ9BA (T : ThrModelD16 I) : Type
  /-- `Γ | k : L ⊢ r = r' : P` -/
  | reg {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} (L : LTyRD16 T.parts Γ l) (r r' : CTm9BA T Γ ξ l .reg)
      (P : CAssnD16 T Γ)
  /-- `Γ | k : L ⊢ t = t' : M` -/
  | lab {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} (L : LTyRD16 T.parts Γ l) (t t' : CTm9BA T Γ ξ l (.lab k))
      (M : LTyRD16 T.parts Γ k)

variable {T : ThrModelD16 I} {𝓔 : CEffAlg9BA T}

/-- An equation with its flag, as a judgement. -/
@[reducible] def CEqJ9BA.judg (b : Bool) : CEqJ9BA T → CJudg9BA T 𝓔
  | .reg L r r' P => .eqReg b L r r' P
  | .lab L t t' M => .eqLab b L t t' M

/-- The equations: the judgements of equality that are derivable.  `b` is `true` where the laws
of threads and locks may be used; `CEq Sg 𝓔 Ax false` is "derived without a law of threads"
(decision 23 of notes/lab-assertions-fork.md §9). -/
abbrev CEq9BA (Sg : SpecsD16 I) (𝓔 : CEffAlg9BA T) (Ax : CAx9BA T) (b : Bool) (j : CEqJ9BA T) : Prop :=
  CDer9BA Sg 𝓔 Ax (j.judg b)

variable {Sg : SpecsD16 I} {Ax : CAx9BA T}

/-- The rule `law`, with the typings that the law has as premises read as derivability. -/
theorem CDer9BA.law' {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l}
    {r r' : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ} {ε ε' : 𝓔.E Γ}
    (hl : CLaw9BA 𝓔 Ax (CDer9BA Sg 𝓔 Ax) b L r r' P) (d : CDer9BA Sg 𝓔 Ax (.reg .part L r P ε))
    (d' : CDer9BA Sg 𝓔 Ax (.reg .part L r' P ε')) : CDer9BA Sg 𝓔 Ax (.eqReg b L r r' P) :=
  .law hl (fun _ h => h) d d'

/-- A law is a law where the laws of threads are allowed. -/
theorem CLaw9BA.toTrue {Ty : CJudg9BA T 𝓔 → Prop} {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}
    {L : LTyRD16 T.parts Γ l} {r r' : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ}
    (h : CLaw9BA 𝓔 Ax Ty b L r r' P) : CLaw9BA 𝓔 Ax Ty true L r r' P := by
  cases b with
  | false => exact h.thr
  | true => exact h

/-- The judgement with the laws of threads allowed: the flag of an equation is set. -/
def CJudg9BA.thr : CJudg9BA T 𝓔 → CJudg9BA T 𝓔
  | .eqReg _ L r r' P => .eqReg true L r r' P
  | .eqLab _ L t t' M => .eqLab true L t t' M
  | j => j

/-- An equation derived without a law of threads is derived. -/
theorem CDer9BA.thr {j : CJudg9BA T 𝓔} (h : CDer9BA Sg 𝓔 Ax j) : CDer9BA Sg 𝓔 Ax j.thr := by
  induction h with
  | law hl h₁ h₂ h₃ => exact .law hl.toTrue h₁ h₂ h₃
  | _ => rule_by_tag SSA.Ref.CDer9BA <;> assumption

/-- An equation derived without a law of threads is derived. -/
theorem CEq9BA.thr {j : CEqJ9BA T} (h : CEq9BA Sg 𝓔 Ax false j) : CEq9BA Sg 𝓔 Ax true j := by
  cases j <;> exact CDer9BA.thr h

end Ref

end SSA
