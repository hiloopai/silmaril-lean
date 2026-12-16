module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.Eq.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.Rules.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Eq.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W}

/-- The forms of equation. -/
inductive CEqJD16 (T : ThrModelD16 I) : Type
  /-- `Γ | k : L ⊢ r = r' : P` -/
  | reg {Γ : Ctx S} {l : S.LTy} (L : LTyRD16 T.parts Γ l) (r r' : CTmD16 T Γ l .reg) (P : CAssnD16 T Γ)
  /-- `Γ | k : L ⊢ t = t' : M` -/
  | lab {Γ : Ctx S} {l k : S.LTy} (L : LTyRD16 T.parts Γ l) (t t' : CTmD16 T Γ l (.lab k))
      (M : LTyRD16 T.parts Γ k)

variable {T : ThrModelD16 I} {𝓔 : CEffAlgD16 T}

/-- An equation with its flag, as a judgement. -/
@[reducible] def CEqJD16.judg (b : Bool) : CEqJD16 T → CJudgD16 T 𝓔
  | .reg L r r' P => .eqReg b L r r' P
  | .lab L t t' M => .eqLab b L t t' M

/-- The equations: the judgements of equality that are derivable.  `b` is `true` where the laws
of threads and locks may be used; `CEq Sg 𝓔 Ax false` is "derived without a law of threads"
(decision 23 of notes/lab-assertions-fork.md §9). -/
abbrev CEqD16 (Sg : SpecsD16 I) (𝓔 : CEffAlgD16 T) (Ax : CAxD16 T) (b : Bool) (j : CEqJD16 T) : Prop :=
  CDerD16 Sg 𝓔 Ax (j.judg b)

variable {Sg : SpecsD16 I} {Ax : CAxD16 T}

/-- The rule `law`, with the typings that the law has as premises read as derivability. -/
theorem CDerD16.law' {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l}
    {r r' : CTmD16 T Γ l .reg} {P : CAssnD16 T Γ} {ε ε' : 𝓔.E Γ}
    (hl : CLawD16 𝓔 Ax (CDerD16 Sg 𝓔 Ax) b L r r' P) (d : CDerD16 Sg 𝓔 Ax (.reg .part L r P ε))
    (d' : CDerD16 Sg 𝓔 Ax (.reg .part L r' P ε')) : CDerD16 Sg 𝓔 Ax (.eqReg b L r r' P) :=
  .law hl (fun _ h => h) d d'

/-- A law is a law where the laws of threads are allowed. -/
theorem CLawD16.toTrue {Ty : CJudgD16 T 𝓔 → Prop} {b : Bool} {Γ : Ctx S} {l : S.LTy}
    {L : LTyRD16 T.parts Γ l} {r r' : CTmD16 T Γ l .reg} {P : CAssnD16 T Γ}
    (h : CLawD16 𝓔 Ax Ty b L r r' P) : CLawD16 𝓔 Ax Ty true L r r' P := by
  cases b with
  | false => exact h.thr
  | true => exact h

/-- The judgement with the laws of threads allowed: the flag of an equation is set. -/
def CJudgD16.thr : CJudgD16 T 𝓔 → CJudgD16 T 𝓔
  | .eqReg _ L r r' P => .eqReg true L r r' P
  | .eqLab _ L t t' M => .eqLab true L t t' M
  | j => j

/-- An equation derived without a law of threads is derived. -/
theorem CDerD16.thr {j : CJudgD16 T 𝓔} (h : CDerD16 Sg 𝓔 Ax j) : CDerD16 Sg 𝓔 Ax j.thr := by
  induction h with
  | law hl h₁ h₂ h₃ => exact .law hl.toTrue h₁ h₂ h₃
  | _ => rule_by_tag SSA.Ref.CDerD16 <;> assumption

/-- An equation derived without a law of threads is derived. -/
theorem CEqD16.thr {j : CEqJD16 T} (h : CEqD16 Sg 𝓔 Ax false j) : CEqD16 Sg 𝓔 Ax true j := by
  cases j <;> exact CDerD16.thr h

end Ref

end SSA
